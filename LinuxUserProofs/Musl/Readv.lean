import LinuxUserProofs.VM.Readv
import LinuxUserProofs.VM.Iovec
import LinuxUserProofs.Musl.Write
import LinuxUserProofs.Musl.Read
import LinuxUserProofs.Musl.Readv.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserProofs.Musl.Readv.Generated

def readvDepth : Nat := 32

def readvArguments (args : CFG.Values Value Reg.count) : RawArguments :=
  ⟨BitVec.signExtend 64 ((args[7].get 64).setWidth 32), args[6].get 64,
    BitVec.signExtend 64 ((args[2].get 64).setWidth 32), 0, 0, 0⟩

def ReadvSourceSeparate (k : KernelData) (file : FileId) (position : Nat) (iov : List Iovec) : Prop :=
  ∀ space, k.currentSpace? = some space → ∀ imported, importIovecs iov = .ok imported →
    imported.request ≠ 0 →
    ∀ regular : ReadIovecRegularContext k ⟨space, file, .regular, imported, position⟩,
      regular.destinationFollowsSource = false

theorem ReadvSourceSeparate.expiredKernel {k file position iov} (h : ReadvSourceSeparate k file position iov)
    (timer state deadline time) : ReadvSourceSeparate (expiredKernel k timer state deadline time) file position iov := by
  intro sp hs imp hi nz regular
  exact h sp hs imp hi nz ⟨regular.size, regular.pages, rfl, regular.contentsPresent, _, rfl⟩

structure ReadvReady (code : CodeMap) (k : KernelData) (a : RawArguments) (iov : List Iovec) :
    Prop where
  table : ∃ table, k.currentFileTable? = some table ∧
    ∀ entry, table.descriptors.get? (a.arg1.setWidth 32).toNat = some entry →
      ∃ file, k.openFiles.openFiles.get? entry.openFileId = some file ∧
        (file.readable?.isSome = true → ∃ id metadata, file.target = .file id ∧
          k.fileSystem.metadata.get? id = some metadata ∧
          (metadata.kind = .directory ∨ (metadata.kind = .regular ∧
            reachesDevtmpfsFile metadata = false ∧ file.hasFlag OpenFlags.O_DIRECT = false ∧
            ∃ size pages,
              k.fileSystem.contents.get? id = some (.known size pages) ∧
              ReadvSourceSeparate k id file.offset iov)))
  space : ∃ space, k.currentSpace? = some space ∧
    ∀ b ∈ iov, NoFilePages space b.address b.length ∧ CodeApart k code space b.address b.length
  count : (a.arg3.setWidth 32).toNat = iov.length
  vector : AddressSpace.isUserRange a.arg2.toNat (16 * iov.length) = true →
    AccessOk k .read a.arg2.toNat (16 * iov.length)
  buffers : IovecsAccessOk k .write iov maxRwCount
  kvm : NoKvm k

structure ReadvCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  iov : List Iovec

def readvSpec (code : CodeMap) : VM.CallsSpec where
  Ctx := ReadvCall
  pre c args m := args = c.args ∧ m = c.mem ∧ WrapperEntry code args m readvDepth ∧
    (VectorEarlyReady false m (readvArguments args) ∨
      IovecsAt m (args[6].get 64) c.iov ∧
      Apart m (args[6].get 64) (16 * c.iov.length) (wrapperFrame args readvDepth).1 readvDepth ∧
      (∀ b ∈ c.iov,
        Apart m (BitVec.ofNat 64 b.address) b.length (wrapperFrame args readvDepth).1
          (readvDepth + 8) ∧
        Apart m (BitVec.ofNat 64 b.address) b.length (args[53].get 64) 8) ∧
      ReadyKeptApart (fun k => ReadvReady code k (readvArguments args) c.iov) m
        [wrapperFrame args readvDepth] ∧
      ∀ b ∈ c.iov, ReadPrefixAllocated m b.address b.length)
  post c o rs := ∃ t s d value k', c.mem.current = some t ∧ rs = [(s, d)] ∧
    CallsKeptApart c.mem s.external t id [wrapperFrame c.args readvDepth] ∧
    WrapperCallBacking c.mem s.external (c.args[4].get 64) ∧
    CallReplied s d Syscalls.Files.Readv.number (· = readvArguments c.args) value k' ∧
    WrapperReturnBacking k' (c.args[4].get 64) value (errnoSlotOf c.args c.mem) o.store.backing ∧
    WrapperReturned c.args c.mem readvDepth value k' t o

@[vm_env "readv"]
def readvEnv : VmEnvironmentFragment KernelData where
  deployment := some fun img _ => WrapperDeployed img
  callees := [syscallCpCallee, syscallRetCallee]

def ReadvContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "readv" = some ⟨Fn.readv.fn, π⟩ →
    Fn.readv.code.Placed π img.code →
    readvEnv.Linked π img.code → readvEnv.HoldsCalls img π →
    SatisfiesCalls img "readv" (readvSpec img.code)

def ReadvReadyKept : Prop :=
  ∀ code a iov, ExpiryKeeps fun k => ReadvReady code k a iov

theorem readvReadyKept : ReadvReadyKept := by
  intro code a iov k file timer state deadline time found target _ h
  obtain ⟨table, ht, entries⟩ := h.table
  refine ⟨⟨table, ht, ?_⟩, h.space, h.count,
    fun range => accessOk_expiredKernel (h.vector range) _ _ _ _,
    iovecsAccessOk_expiredKernel h.buffers _ _ _ _, noKvm_expiredKernel h.kvm _ _ _ _⟩
  intro entry he
  obtain ⟨f,hf,ok⟩ := entries entry he
  apply expiredKernel_openFile_ready deadline time found target _ _ ⟨f,hf,?_⟩
  · intro f g eq hg
    exact (openFile_access_of_status eq).1.trans hg
  · rintro f ⟨id, _, ht, _⟩
    exact Or.inl ⟨id, ht⟩
  · intro readable
    obtain ⟨id,md,targetFile,hmd,kind⟩ := ok readable
    refine ⟨id,md,targetFile,hmd,kind.imp_right ?_⟩
    rintro ⟨regular,fs,direct,size,pages,contents,sep⟩
    exact ⟨regular,fs,direct,size,pages,contents,sep.expiredKernel file state deadline time⟩

example : Fn.readv.code.relocs.map (·.sym) = ["__syscall_cp", "__syscall_ret"] := by decide

example : Syscalls.Files.Readv.number = 19 := rfl

namespace Sanity

theorem armedIo_bufApart {b : BitVec 64} {n : Nat} (blo : 65536 ≤ b.toNat)
    (bh : b.toNat + n ≤ 69632) : Apart armedIoMem 0x11000 1 b n := by
  intro i hi j hj cell hc hd
  obtain rfl : i = 0 := by omega
  have eq : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have loc : Memory.location armedIoSpace 69632 = some (1, 0) := by decide +kernel
  change Memory.location armedIoSpace 69632 = some cell at hc
  rw [loc] at hc
  cases hc
  rw [eq, Memory.location_of_mapping _ _ _ 0 (armedIo_mapped (by omega) (by omega)) rfl] at hd
  cases hd

private theorem armedIo_bufAllocated : ReadPrefixAllocated armedIoMem 0x11000 1 := by
  intro space hs store next count within
  change some armedIoSpace = some space at hs
  cases hs
  have short := readPrefix_length armedIoSpace store .write 1 0x11000
  rw [accessiblePrefix_of_nextPage next]
  obtain rfl | rfl : count = 0 ∨ count = 1 := by omega
  · rfl
  · decide +kernel

private theorem readv_pre_fixture (code : CodeMap) (hcode : ArmedIoCode code) :
    (readvSpec code).pre ⟨armedIoArgs 4 0x10200 1, armedIoMem, [⟨0x11000, 1⟩]⟩
      (armedIoArgs 4 0x10200 1) armedIoMem := by
  have rsi : (armedIoArgs 4 0x10200 1)[6].get 64 = 0x10200 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have fs : (armedIoArgs 4 0x10200 1)[53].get 64 = 0x10000 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have sp : (armedIoArgs 4 0x10200 1)[4].get 64 = 0x10300 := by
    simp only [armedIoArgs, Vector.getElem_ofFn]; rfl
  have frame : wrapperFrame (armedIoArgs 4 0x10200 1) readvDepth = (0x102e0, 32) := by
    simp only [wrapperFrame, sp, readvDepth]; rfl
  refine ⟨rfl, rfl, armedIo_entry code hcode _ _ _ (by decide), .inr ⟨?_, ?_, ?_, fun k hk => ?_,
    fun b hb => by obtain rfl := List.mem_singleton.mp hb; exact armedIo_bufAllocated⟩⟩
  · rw [rsi]
    refine ⟨⟨by decide, armedIo_accessible (by decide) (by decide) _ rfl⟩, fun i hi => ?_⟩
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change (memLoad armedIoMem 0x10200 64).toNat = 0x11000 ∧ (memLoad armedIoMem 0x10208 64).toNat = 1
    decide +kernel
  · rw [rsi, frame]
    exact armedIo_apart (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  · intro b hb
    obtain rfl : b = ⟨0x11000, 1⟩ := List.mem_singleton.mp hb
    rw [frame, fs]
    exact ⟨armedIo_bufApart (by decide) (by decide), armedIo_bufApart (by decide) (by decide)⟩
  obtain ⟨⟨b, rfl⟩, _⟩ := hk
  have args : readvArguments (armedIoArgs 4 0x10200 1) = ⟨4, 0x10200, 1, 0, 0, 0⟩ := by
    simp only [readvArguments, armedIoArgs, Vector.getElem_ofFn]; rfl
  rw [args]
  have kinds : armedIoSpace.mappings.toList.all (fun x => match x.2.kind with
      | .sharedFile _ _ => false | _ => true) = true := by decide +kernel
  refine ⟨⟨armedIoTable, rfl, fun e he => ?_⟩, ⟨armedIoSpace, rfl, fun x hx => ?_⟩, rfl,
    fun _ => ?_, ⟨?_, trivial⟩, ⟨armedIo_callsReady.kvm.files, armedIo_callsReady.kvm.vms⟩⟩
  · have h4 : armedIoTable.descriptors.get? 4 = some ⟨1, false⟩ := by decide +kernel
    change armedIoTable.descriptors.get? 4 = some e at he
    rw [h4] at he
    cases he
    have hf : armedIoMem.openFiles.openFiles.get? 1 = some armedIoFile := by decide +kernel
    have hmeta : armedIoFiles.metadata.get? 1 = some (armedIoMeta .regular) := by decide +kernel
    have hdev : reachesDevtmpfsFile (armedIoMeta .regular) = false := by decide +kernel
    refine ⟨armedIoFile, hf, fun _ => ⟨1, armedIoMeta .regular, rfl, hmeta,
      .inr ⟨rfl, hdev, by decide +kernel, 1, {}, rfl, ?_⟩⟩⟩
    intro sp hs imp _ _ regular
    change some armedIoSpace = some sp at hs
    cases hs
    unfold ReadIovecRegularContext.destinationFollowsSource
    rw [List.any_eq_false]
    intro _ _
    simp only [Bool.not_eq_true, List.any_eq_false]
    rintro ⟨page, mapping⟩ hmem
    have anon := List.all_eq_true.mp kinds _ hmem
    revert anon
    dsimp only
    cases mapping.kind <;> simp
  · obtain rfl : x = ⟨0x11000, 1⟩ := List.mem_singleton.mp hx
    refine ⟨?_, ?_⟩
    · intro p lo hi m hm
      change 17 ≤ p at lo
      change p ≤ 17 at hi
      obtain rfl : p = 17 := by omega
      have h17 : armedIoSpace.mapping? 17 = some (armedIoMap 1) := by decide +kernel
      rw [h17] at hm
      cases hm
      rfl
    · intro sid sp hsp y hy i hi place _ hcode'
      change ((∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩ armedIoSpace).get? sid
        = some sp at hsp
      obtain ⟨n⟩ := sid
      cases n <;> try contradiction
      change some armedIoSpace = some sp at hsp
      cases hsp
      rw [(hcode y hy).2] at hcode'
      cases hcode'
  · exact armedIo_accessOk b .read (p := 0) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact armedIo_accessOk b .write (p := 1) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)

theorem readv_pre_armed (code : CodeMap) (hcode : ArmedIoCode code) :
    (readvSpec code).pre ⟨armedIoArgs 4 0x10200 1, armedIoMem, [⟨0x11000, 1⟩]⟩
      (armedIoArgs 4 0x10200 1) armedIoMem ∧ ¬NoArmedTimer armedIoMem :=
  ⟨readv_pre_fixture code hcode, armedIo_noArmed⟩

theorem readv_pre_rejects_tty (code : CodeMap) :
    ¬(readvSpec code).pre ⟨armedIoArgs 5 0x10200 1, armedIoMem, [⟨0x11000, 1⟩]⟩
      (armedIoArgs 5 0x10200 1) armedIoMem := by
  have args : readvArguments (armedIoArgs 5 0x10200 1) = ⟨5, 0x10200, 1, 0, 0, 0⟩ := by
    simp only [readvArguments, armedIoArgs, Vector.getElem_ofFn]; rfl
  rintro ⟨-, -, -, early | ⟨-, -, -, ready, -⟩⟩
  · rw [args] at early
    have check := early.of_access (table := armedIoTable) (entry := ⟨2, false⟩) (file := armedIoTty)
      rfl (by decide +kernel) (by decide +kernel) (by decide)
    exact (by decide : ¬((1 : Nat) = 0 ∨ maxIovCount < 1 ∨ AddressSpace.isUserRange 66048 16 = false)) check
  · have h := ready _ (KeptApart.refl _ _)
    rw [args] at h
    obtain ⟨t, ht, entries⟩ := h.table
    change some armedIoTable = some t at ht
    cases ht
    obtain ⟨f, hf, good⟩ := entries ⟨2, false⟩ (by decide +kernel)
    have hf' : armedIoMem.openFiles.openFiles.get? 2 = some armedIoTty := by decide +kernel
    rw [hf'] at hf
    cases hf
    obtain ⟨_, _, target, _⟩ := good (by decide)
    cases target

end Sanity

end LinuxUserProofs.Musl
