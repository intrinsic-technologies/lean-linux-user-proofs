import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.Memcpy.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.Musl.Memcpy.Generated

def MemcpyContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "memcpy" = some ⟨Fn.memcpy.fn, π⟩ →
    Satisfies img "memcpy" (memcpySpec img.code)

def CopyTlsEnvHoldsContract : Prop :=
  ∀ (img : Image KernelData) (π π' : Placement),
    img.entry "memcpy" = some ⟨Fn.memcpy.fn, π'⟩ → copyTlsEnv.Holds img π

theorem copyTlsEnv_holds (img : Image KernelData) (π π' : Placement)
    (entry : img.entry "memcpy" = some ⟨Fn.memcpy.fn, π'⟩) : copyTlsEnv.Holds img π :=
  ⟨memcpy_satisfies img π' entry, trivial⟩

def memcpyStoreFrameSpec (code : CodeMap) : FnSpec KernelData :=
  { memcpySpec code with
    post := fun c o => (memcpySpec code).post c o ∧
      StoreFrame c.2 o.store [(c.1[7].get 64, (c.1[2].get 64).toNat)] }

theorem memcpy_satisfies_storeFrame (img : Image KernelData) (π : Placement)
    (entry : img.entry "memcpy" = some ⟨Fn.memcpy.fn, π⟩) :
    Satisfies img "memcpy" (memcpyStoreFrameSpec img.code) := by
  intro c args m pre
  obtain ⟨t, o, enter, run, post⟩ := memcpy_satisfies img π entry c args m pre
  refine ⟨t, o, enter, run, post, .of_keptApart post.2.2.2.2.1 post.2.2.2.2.2.2 ?_⟩
  rw [VM.exec_nextPage run, Thread.enterFn_store enter, pre.2.1]

theorem memcpy_relocs : Fn.memcpy.code.relocs = [] ∧ Fn.memcpy.code.links = [] := ⟨rfl, rfl⟩

example (img : Image KernelData) (π : Placement) :
    copyTlsEnv.Holds img π ↔ Satisfies img "memcpy" (memcpySpec img.code) := by
  simp [VmEnvironmentFragment.Holds, copyTlsEnv, AllOf]

section Concrete

namespace Sanity

private def onePage : AddressSpace where
  regions := (∅ : Std.TreeMap Nat AddressSpace.Region).insert 0
    { pageCount := 1, permissions := {read := true, write := true} }
  pages := (∅ : Std.TreeMap Nat AddressSpace.Page).insert 0 {backing := some 0}

private def onePageMem : KernelData where
  current := some ⟨1⟩
  tasks := (∅ : Std.TreeMap Tid Task compare).insert ⟨1⟩ { process := ⟨1⟩, phase := .user }
  spaces := (∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩ onePage
  backing := {nextPage := 1}

private def onePageMapping : AddressSpace.Mapping :=
  { backing := some 0, permissions := { read := true, write := true } }

private theorem onePage_mapped {a : Nat} (h : a < 4096) :
    (Memory.space onePageMem).mappingAt? a = some onePageMapping := by
  have finite : ∀ p : Fin 1, onePage.mapping? p.val = some onePageMapping := by decide +kernel
  exact finite ⟨a / 4096, by omega⟩

private theorem onePage_loc {a : Nat} (h : a < 4096) :
    Memory.location (Memory.space onePageMem) a = some (0, a % 4096) :=
  Memory.location_of_mapping _ _ _ _ (onePage_mapped h) rfl

private theorem onePage_access {a n : Nat} (h : a + n ≤ 4096)
    (mode : X86.Helpers.Memory_Access_Type)
    (ok : onePageMapping.pagePermissions.allows (LinuxUser.Machine.Platform.access mode) = true) :
    Accessible mode onePageMem (BitVec.ofNat 64 a) n := by
  intro i hi
  have eq : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  rw [eq]
  exact ⟨_, onePage_mapped (by omega), ok⟩

private theorem onePage_apart {a n b k : Nat} (ha : a + n ≤ 4096) (hb : b + k ≤ 4096)
    (hdis : a + n ≤ b ∨ b + k ≤ a) :
    Apart onePageMem (BitVec.ofNat 64 a) n (BitVec.ofNat 64 b) k := by
  intro i hi j hj c hc
  have atI : (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a + i := by
    rw [← BitVec.ofNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have atJ : (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b + j := by
    rw [← BitVec.ofNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [atI, onePage_loc (by omega)] at hc
  rw [atJ, onePage_loc (by omega), ← hc]
  intro eq
  have := congrArg Prod.snd (Option.some.inj eq)
  simp only at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

private def copyArgs : CFG.Values Value Reg.count := Vector.ofFn fun i =>
  ⟨64, match i.val with | 2 => 3 | 4 => 128 | 6 => 1 | 7 => 64 | _ => 0⟩

end Sanity

open Sanity

theorem memcpy_pre_concrete (code : CodeMap) (apart : ∀ x ∈ code, Apart onePageMem x.1 1 64 3) :
    (memcpySpec code).pre (copyArgs, onePageMem) copyArgs onePageMem := by
  refine ⟨rfl, rfl, rfl, ⟨by decide, onePage_access (a := 1) (n := 3) (by decide) _ rfl⟩,
    ⟨by decide, onePage_access (a := 64) (n := 3) (by decide) _ rfl, apart⟩,
    onePage_apart (a := 1) (n := 3) (b := 64) (k := 3) (by decide) (by decide) (.inl (by decide)),
    ⟨by decide, onePage_access (a := 128) (n := 8) (by decide) _ rfl⟩,
    onePage_apart (a := 128) (n := 8) (b := 64) (k := 3) (by decide) (by decide)
      (.inr (by decide)), ?_⟩
  decide +kernel

theorem memcpy_destination_injective_concrete : DestinationInjective onePageMem 64 3 := by
  intro x y hx hy hne c hcx hcy
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  rw [h64] at hx hy
  rw [onePage_loc (by omega)] at hcx
  rw [onePage_loc (by omega), ← hcx] at hcy
  have := congrArg Prod.snd (Option.some.inj hcy)
  simp only at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hne this.symm

private noncomputable def copied : KernelData := memStore onePageMem 64 (memLoad onePageMem 1 24)

private noncomputable def copyOut (m : KernelData) : CFG.Output Value KernelData Reg.count :=
  { values := (copyArgs.set 0 ⟨64, 64⟩).set 4 ⟨64, 128 + 8⟩
    tag := some ⟨64, memLoad onePageMem 128 64⟩
    store := m }

theorem memcpy_post_concrete (code : CodeMap) (apart : ∀ x ∈ code, Apart onePageMem x.1 1 64 3) :
    (memcpySpec code).post (copyArgs, onePageMem) (copyOut copied) := by
  have hw : Writable code onePageMem 64 (24 / 8) :=
    ⟨by decide, onePage_access (a := 64) (n := 3) (by decide) _ rfl, apart⟩
  refine ⟨rfl, rfl, ?_, rfl, ?_, fun _ => ?_, ?_⟩
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact ⟨memStore_kernel_eq _ _ _, fun a ha hap =>
      memLoad_memStore_apart_kernel _ _ ha (hap (64, 3) (List.mem_singleton_self _))⟩
  · exact memLoad_memStore_kernel code onePageMem 64 (by decide) (by decide) _ hw
  · exact LoadsKept.store rfl 64 (memLoad onePageMem 1 24)

private theorem copied_kept : KeptApart onePageMem copied [(64, 3)] :=
  ⟨memStore_kernel_eq _ _ _, fun _ ha hap =>
    memLoad_memStore_apart_kernel _ _ ha (hap (64, 3) (List.mem_singleton_self _))⟩

theorem memcpy_post_rejects_wrong_byte (code : CodeMap)
    (apart : ∀ x ∈ code, Apart onePageMem x.1 1 64 3) :
    ¬(memcpySpec code).post (copyArgs, onePageMem)
      (copyOut (memStore onePageMem 64 (memLoad onePageMem 1 24 ^^^ 1))) := by
  have hw : Writable code onePageMem 64 (24 / 8) :=
    ⟨by decide, onePage_access (a := 64) (n := 3) (by decide) _ rfl, apart⟩
  rintro ⟨-, -, -, -, -, hcopy, -⟩
  have h := hcopy memcpy_destination_injective_concrete
  change memLoad (memStore onePageMem 64 (memLoad onePageMem 1 24 ^^^ 1)) 64 24 =
    memLoad onePageMem 1 24 at h
  rw [memLoad_memStore_kernel code onePageMem 64 (by decide) (by decide) _ hw] at h
  have h0 := congrArg (fun v : BitVec 24 => v.getLsbD 0) h
  simp at h0

theorem memcpy_post_rejects_overwrite (code : CodeMap)
    (apart : ∀ x ∈ code, Apart onePageMem x.1 1 67 1) :
    ¬(memcpySpec code).post (copyArgs, onePageMem)
      (copyOut (memStore copied 67 (memLoad onePageMem 67 8 + 1))) := by
  have hw : Writable code copied 67 (8 / 8) :=
    copied_kept.writable ⟨by decide, onePage_access (a := 67) (n := 1) (by decide) _ rfl, apart⟩
  rintro ⟨-, -, -, -, hkept, -⟩
  have hap : ∀ w ∈ [((64 : BitVec 64), (3 : Nat))], Apart onePageMem 67 8 w.1 w.2 := by
    simp only [List.mem_singleton, forall_eq]
    exact onePage_apart (a := 67) (n := 8) (b := 64) (k := 3) (by decide) (by decide)
      (.inr (by decide))
  have hb := memByte_of_memLoad_eq (hkept.2 67 (by decide) hap) 0 (by decide)
  change memByte (memStore copied 67 (memLoad onePageMem 67 8 + 1)) (67 + BitVec.ofNat 64 0) =
    memByte onePageMem (67 + BitVec.ofNat 64 0) at hb
  rw [← storedByte_memLoad _ 67 0 (n := 8) (by decide),
    ← storedByte_memLoad onePageMem 67 0 (n := 8) (by decide),
    memLoad_memStore_kernel code copied 67 (by decide) (by decide) _ hw] at hb
  have h := congrArg UInt8.toNat hb
  simp [storedByte, BitVec.toNat_add] at h
  have := (memLoad onePageMem 67 8).isLt
  omega

theorem memcpy_frame_post_concrete (code : CodeMap)
    (apart : ∀ x ∈ code, Apart onePageMem x.1 1 64 3) :
    (memcpyStoreFrameSpec code).post (copyArgs, onePageMem) (copyOut copied) :=
  ⟨memcpy_post_concrete code apart, StoreFrame.store onePageMem 64 (memLoad onePageMem 1 24)⟩

private theorem memLoad_nextPage (m : KernelData) (p : Nat) (a : BitVec 64) (n : Nat) :
    memLoad {m with backing := {m.backing with nextPage := p}} a n = memLoad m a n :=
  memLoad_congr fun _ _ => rfl

private theorem nextPage_backing {m₀ m : KernelData} (h : ∃ b, m = {m₀ with backing := b}) (p : Nat) :
    ∃ b, {m with backing := {m.backing with nextPage := p}} = {m₀ with backing := b} := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨_, rfl⟩

private noncomputable def cursorReset : KernelData :=
  {copied with backing := {copied.backing with nextPage := 0}}

theorem memcpy_post_allows_cursor_reset (code : CodeMap)
    (apart : ∀ x ∈ code, Apart onePageMem x.1 1 64 3) :
    (memcpySpec code).post (copyArgs, onePageMem) (copyOut cursorReset) ∧
      ¬(memcpyStoreFrameSpec code).post (copyArgs, onePageMem) (copyOut cursorReset) := by
  obtain ⟨r0, r4, saved, tag, kept, copy, loads⟩ := memcpy_post_concrete code apart
  refine ⟨⟨r0, r4, saved, tag, ⟨?_, fun a ha hap => ?_⟩, fun inj => ?_,
    fun a bits low ap => ?_⟩, fun h => absurd h.2.nextPage (by decide)⟩
  · exact nextPage_backing (m := copied) kept.1 0
  · exact (memLoad_nextPage copied 0 a 64).trans (kept.2 a ha hap)
  · exact (memLoad_nextPage copied 0 _ _).trans (copy inj)
  · exact (memLoad_nextPage copied 0 a bits).trans (loads a bits low ap)

end Concrete

end LinuxUserProofs.Musl
