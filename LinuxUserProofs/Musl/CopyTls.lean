import LinuxUserProofs.Musl.Memcpy.Proof
import LinuxUserProofs.Musl.InitTls.Generated
import LinuxUserProofs.VM.AllocationCursor
import X86Proofs.VM.EnvAttr
import X86Proofs.VM.Pcrel
import X86Proofs.VM.Registry

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.Musl.InitTls.Generated
open LinuxUserProofs.VM (StepsN PrefixBound PureCallBound)

@[vm_env "__copy_tls"]
def copyTlsEnv : VmEnvironmentFragment KernelData where
  callees := [
    { name := "memcpy", sig := FnSig.abi, spec := fun img _ => memcpySpec img.code,
      source := ``memcpy_satisfies }]

abbrev libcTlsHead (libc : BitVec 64) : BitVec 64 := libc + 16

abbrev libcTlsSize (libc : BitVec 64) : BitVec 64 := libc + 24

abbrev libcTlsAlign (libc : BitVec 64) : BitVec 64 := libc + 32

abbrev libcTlsCnt (libc : BitVec 64) : BitVec 64 := libc + 40

def tlsTd (mem tlsSize align : BitVec 64) : BitVec 64 :=
  -align &&& (mem + tlsSize - 200)

structure StoreFrame (m₀ m : KernelData) (writes : List Range) : Prop where
  backing : ∃ b, m = {m₀ with backing := b}
  nextPage : m.backing.nextPage = m₀.backing.nextPage
  loads : LoadsKept m₀ m₀ m writes

namespace StoreFrame

variable {m₀ m₁ m₂ m : KernelData} {W W' : List Range}

theorem keptApart (h : StoreFrame m₀ m W) : KeptApart m₀ m W :=
  ⟨h.backing, fun a => h.loads a 64⟩

theorem of_keptApart (h : KeptApart m₀ m W) (loads : LoadsKept m₀ m₀ m W)
    (nextPage : m.backing.nextPage = m₀.backing.nextPage) : StoreFrame m₀ m W :=
  ⟨h.1, nextPage, loads⟩

theorem refl (m : KernelData) (W : List Range) : StoreFrame m m W :=
  ⟨⟨m.backing, rfl⟩, rfl, fun _ _ _ _ => rfl⟩

theorem store (m : KernelData) (a : BitVec 64) {n : Nat} (v : BitVec n) :
    StoreFrame m (memStore m a v) [(a, n / 8)] :=
  ⟨memStore_kernel_eq m a v, nextPage_memStore m a v, LoadsKept.store rfl a v⟩

theorem mono (h : StoreFrame m₀ m W) (hsub : ∀ w ∈ W, w ∈ W') : StoreFrame m₀ m W' :=
  ⟨h.backing, h.nextPage, fun a bits low ap => h.loads a bits low fun w hw => ap w (hsub w hw)⟩

theorem trans (h₁ : StoreFrame m₀ m₁ W) (h₂ : StoreFrame m₁ m₂ W') :
    StoreFrame m₀ m₂ (W ++ W') :=
  ⟨(h₁.keptApart.trans h₂.keptApart).1, h₂.nextPage.trans h₁.nextPage,
    h₁.loads.trans fun a bits low ap =>
      h₂.loads a bits low fun w hw => Apart.of_space h₁.keptApart.space (ap w hw)⟩

end StoreFrame

structure TlsModule where
  addr : BitVec 64
  image : BitVec 64
  len : BitVec 64
  offset : BitVec 64

def TlsModule.fields (p : TlsModule) : List (BitVec 64) :=
  [p.addr, p.addr + 8, p.addr + 16, p.addr + 40]

def fieldsOf : List TlsModule → List (BitVec 64)
  | [] => []
  | p :: ps => p.fields ++ fieldsOf ps

def TlsChain (m : KernelData) : BitVec 64 → List TlsModule → Prop
  | head, [] => head = 0
  | head, p :: ps => head = p.addr ∧ p.addr ≠ 0 ∧ (∀ a ∈ p.fields, Readable m a 8) ∧
      memLoad m (p.addr + 8) 64 = p.image ∧ memLoad m (p.addr + 16) 64 = p.len ∧
      memLoad m (p.addr + 40) 64 = p.offset ∧ TlsChain m (memLoad m p.addr 64) ps

def headOf : List TlsModule → BitVec 64
  | [] => 0
  | p :: _ => p.addr

theorem TlsChain.head {m : KernelData} {head : BitVec 64} {ps : List TlsModule}
    (h : TlsChain m head ps) : head = headOf ps := by
  cases ps with
  | nil => exact h
  | cons p ps => exact h.1

def loopWrites (d ret td : BitVec 64) : List TlsModule → List Range
  | [] => []
  | p :: ps => (d, 8) :: (ret, 8) :: (td - p.offset, p.len.toNat) :: loopWrites (d + 8) ret td ps

def ModulesOk (code : CodeMap) (m : KernelData) (d ret td : BitVec 64) : List TlsModule → Prop
  | [] => True
  | p :: ps => Writable code m d 8 ∧ Writable code m ret 8 ∧ Readable m ret 8 ∧
      Readable m p.image p.len.toNat ∧ Writable code m (td - p.offset) p.len.toNat ∧
      Apart m p.image p.len.toNat (td - p.offset) p.len.toNat ∧
      Apart m ret 8 (td - p.offset) p.len.toNat ∧ ModulesOk code m (d + 8) ret td ps

structure CopyTlsCall where
  args : CFG.Values Value Reg.count
  mem : KernelData
  mods : List TlsModule

namespace CopyTlsCall

variable (c : CopyTlsCall) (libc : BitVec 64)

abbrev rsp : BitVec 64 := c.args[4].get 64

abbrev block : BitVec 64 := c.args[7].get 64

noncomputable abbrev td : BitVec 64 :=
  tlsTd c.block (memLoad c.mem (libcTlsSize libc) 64) (memLoad c.mem (libcTlsAlign libc) 64)

def pushes : List Range := [(c.rsp - 8, 8), (c.rsp - 16, 8), (c.rsp - 24, 8), (c.rsp - 32, 8)]

noncomputable def loop : List Range := loopWrites (c.block + 8) (c.rsp - 48) (c.td libc) c.mods

noncomputable def final : List Range := [(c.block, 8), (c.td libc + 8, 8)]

def saved : List (BitVec 64) := [c.rsp - 32, c.rsp - 24, c.rsp - 16, c.rsp - 8, c.rsp]

noncomputable def pushed : KernelData :=
  memStore (memStore (memStore (memStore c.mem (c.rsp - 8) (c.args[13].get 64))
    (c.rsp - 16) (c.args[12].get 64)) (c.rsp - 24) (c.args[5].get 64))
    (c.rsp - 32) (c.args[3].get 64)

end CopyTlsCall

structure CopyTlsOk (libc : BitVec 64) (code : CodeMap) (c : CopyTlsCall) : Prop where
  df : c.args[22].get 1 = 0
  wide : ∀ i : Fin Reg.count, i ∈ [3, 5, 12, 13] → c.args[i] = ⟨64, c.args[i].get 64⟩
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  ret : Readable c.mem c.rsp 8
  retLow : (memLoad c.mem c.rsp 64).toNat < Memory.userLimit
  pushes : ∀ w ∈ c.pushes, Writable code c.mem w.1 8 ∧ Readable c.mem w.1 8
  libcFields : ∀ k ∈ [16, 24, 32, 40], Readable c.mem (libc + k) 8
  chain : TlsChain c.mem (memLoad c.mem (libcTlsHead libc) 64) c.mods
  modules : ModulesOk code c.mem (c.block + 8) (c.rsp - 48) (c.td libc) c.mods
  dtv : Writable code c.mem c.block 8
  dtvLink : Writable code c.mem (c.td libc + 8) 8
  pushesApart : ApartAll c.mem ([libc + 16, libc + 24, libc + 32, libc + 40, c.rsp] ++
    fieldsOf c.mods) c.pushes
  savedApart : ApartAll c.mem [c.rsp - 8] [(c.rsp - 16, 8), (c.rsp - 24, 8), (c.rsp - 32, 8)] ∧
    ApartAll c.mem [c.rsp - 16] [(c.rsp - 24, 8), (c.rsp - 32, 8)] ∧
    ApartAll c.mem [c.rsp - 24] [(c.rsp - 32, 8)]
  loopApart : ApartAll c.mem ([libc + 40] ++ c.saved ++ fieldsOf c.mods) (c.loop libc)
  finalApart : ApartAll c.mem c.saved (c.final libc)
  finalPair : Apart c.mem c.block 8 (c.td libc + 8) 8

def copyTargets (d td : BitVec 64) : List TlsModule → List Range
  | [] => []
  | p :: ps => (d, 8) :: (td - p.offset, p.len.toNat) :: copyTargets (d + 8) td ps

def ModulesCopied (m₀ m : KernelData) (d td : BitVec 64) : List TlsModule → Prop
  | [] => True
  | p :: ps => memLoad m d 64 = td - p.offset ∧
      (∀ i < p.len.toNat,
        memLoad m (td - p.offset + BitVec.ofNat 64 i) 8 = memLoad m₀ (p.image + BitVec.ofNat 64 i) 8) ∧
      ModulesCopied m₀ m (d + 8) td ps

structure CopyTlsCall.CopiesApart (c : CopyTlsCall) (libc : BitVec 64) : Prop where
  targets : (copyTargets (c.block + 8) (c.td libc) c.mods ++ c.final libc).Pairwise
    fun w w' => Apart c.mem w.1 w.2 w'.1 w'.2
  injective : ∀ p ∈ c.mods, DestinationInjective c.mem (c.td libc - p.offset) p.len.toNat
  images : ∀ p ∈ c.mods,
    ∀ w ∈ c.pushes ++ copyTargets (c.block + 8) (c.td libc) c.mods ++ c.final libc ++
      [(c.rsp - 48, 8)], Apart c.mem p.image p.len.toNat w.1 w.2
  returnSlot : ∀ w ∈ copyTargets (c.block + 8) (c.td libc) c.mods,
    Apart c.mem w.1 w.2 (c.rsp - 48) 8

def CopyTlsCall.ctxSize (c : CopyTlsCall) : Nat := c.mods.length + (c.mods.map (·.len.toNat)).sum

def CopyTlsReturned (libc : BitVec 64) (c : CopyTlsCall) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  o.values[0] = ⟨64, c.td libc⟩ ∧ o.values[4] = ⟨64, c.rsp + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.args o.values ∧
    o.tag = some ⟨64, memLoad c.mem c.rsp 64⟩ ∧
    memLoad o.store c.block 64 = memLoad c.mem (libcTlsCnt libc) 64 ∧
    memLoad o.store (c.td libc + 8) 64 = c.block ∧
    KeptApart c.mem o.store (c.pushes ++ c.loop libc ++ c.final libc)

def copyTlsSpec (libc : BitVec 64) (code : CodeMap) : FnSpec KernelData where
  Ctx := CopyTlsCall
  pre c args m := args = c.args ∧ m = c.mem ∧ CopyTlsOk libc code c
  post c o := CopyTlsReturned libc c o ∧
    (c.CopiesApart libc → ModulesCopied c.mem o.store (c.block + 8) (c.td libc) c.mods) ∧
    LoadsKept c.mem c.mem o.store (c.pushes ++ c.loop libc ++ c.final libc)

section Proof

variable {img : Image KernelData} {π : Placement}

abbrev copyAt (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count)
    (m : KernelData) : Thread KernelData :=
  ⟨"__copy_tls", b, 0, ⟨v, body, m⟩, []⟩

theorem libc_addrs (hplaced : Fn.__copy_tls.code.Placed π img.code) :
    π.pc Fn.__copy_tls.code 7 + 7 + BitVec.signExtend 64 (π.rel32 Fn.__copy_tls.code 0) =
      π.sym "__libc" + 24 ∧
    π.pc Fn.__copy_tls.code 8 + 7 + BitVec.signExtend 64 (π.rel32 Fn.__copy_tls.code 1) =
      π.sym "__libc" + 32 ∧
    π.pc Fn.__copy_tls.code 9 + 7 + BitVec.signExtend 64 (π.rel32 Fn.__copy_tls.code 2) =
      π.sym "__libc" + 16 ∧
    π.pc Fn.__copy_tls.code 26 + 7 + BitVec.signExtend 64 (π.rel32 Fn.__copy_tls.code 4) =
      π.sym "__libc" + 40 :=
  ⟨hplaced.pcrel_eq_sym_add (r := 0) (rl := ⟨0x14, .pc32, "__libc", 20⟩) rfl (.inl rfl)
      (by decide),
    hplaced.pcrel_eq_sym_add (r := 1) (rl := ⟨0x1b, .pc32, "__libc", 28⟩) rfl (.inl rfl)
      (by decide),
    hplaced.pcrel_eq_sym_add (r := 2) (rl := ⟨0x22, .pc32, "__libc", 12⟩) rfl (.inl rfl)
      (by decide),
    hplaced.pcrel_eq_sym_add (r := 4) (rl := ⟨0x64, .pc32, "__libc", 36⟩) rfl (.inl rfl)
      (by decide)⟩

theorem CopyTlsCall.pushed_kept (c : CopyTlsCall) : KeptApart c.mem c.pushed c.pushes :=
  (((KeptApart.store _ _ _).trans (KeptApart.store _ _ _)).trans
    (KeptApart.store _ _ _)).trans (KeptApart.store _ _ _)

private theorem loopWrites_target {td ret : BitVec 64} {x : Range} :
    ∀ {ps d}, x ∈ loopWrites d ret td ps → x ∈ copyTargets d td ps ∨ x = (ret, 8)
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | _ :: _, _, hx => by
    simp only [loopWrites, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact .inl (.head _)
    · exact .inr rfl
    · exact .inl (.tail _ (.head _))
    · rcases loopWrites_target hx with ht | hr
      · exact .inl (.tail _ (.tail _ ht))
      · exact .inr hr

private structure LoopCopies (c : CopyTlsCall) (libc d : BitVec 64) (ps : List TlsModule)
    (m : KernelData) : Prop where
  members : ps ⊆ c.mods
  targets : copyTargets d (c.td libc) ps ⊆ copyTargets (c.block + 8) (c.td libc) c.mods
  apart : (copyTargets d (c.td libc) ps ++ c.final libc).Pairwise
    fun x y => Apart c.mem x.1 x.2 y.1 y.2
  source : ∀ p ∈ ps, memLoad m p.image (8 * p.len.toNat) = memLoad c.mem p.image (8 * p.len.toNat)
  finish : ∀ z, LoadsKept c.mem m z (loopWrites d (c.rsp - 48) (c.td libc) ps ++ c.final libc) →
    ModulesCopied c.mem z d (c.td libc) ps → ModulesCopied c.mem z (c.block + 8) (c.td libc) c.mods

private theorem ModulesOk.image_readable {code : CodeMap} {m : KernelData} {d ret td : BitVec 64}
    {ps : List TlsModule} (ok : ModulesOk code m d ret td ps) {p : TlsModule}
    (hp : p ∈ ps) : Readable m p.image p.len.toNat := by
  induction ps generalizing d with
  | nil => contradiction
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | ht
    · exact ok.2.2.2.1
    · exact ih ok.2.2.2.2.2.2.2 ht

private theorem pushed_loads_kept (c : CopyTlsCall) : LoadsKept c.mem c.mem c.pushed c.pushes :=
    (((LoadsKept.store rfl _ _).trans (LoadsKept.store (by simp) _ _)).trans
      (LoadsKept.store (by simp) _ _)).trans (LoadsKept.store (by simp) _ _)

private theorem copies_start {c : CopyTlsCall} {libc : BitVec 64} {code : CodeMap}
    (h : CopyTlsOk libc code c) (ha : c.CopiesApart libc) :
    LoopCopies c libc (c.block + 8) c.mods c.pushed := by
  have frame := pushed_loads_kept c
  refine ⟨fun _ hx => hx, fun _ hx => hx, ha.targets, ?_, fun _ _ h => h⟩
  intro p hp
  apply frame
  · simpa using (h.modules.image_readable hp).1
  · intro x hx
    simpa using ha.images p hp x (by simp [hx])

private theorem copies_next {c : CopyTlsCall} {libc d pc : BitVec 64} {p : TlsModule} {ps}
    {code : CodeMap} {m out : KernelData}
    (ha : c.CopiesApart libc) (inv : LoopCopies c libc d (p :: ps) m)
    (hs : Memory.space m = Memory.space c.mem)
    (wd : Writable code m d 8) (ok : ModulesOk code c.mem d (c.rsp - 48) (c.td libc) (p :: ps))
    (frame : LoadsKept c.mem
      (memStore (memStore m d (c.td libc - p.offset)) (c.rsp - 48) pc) out
      [(c.td libc - p.offset, p.len.toNat)])
    (copied : memLoad out (c.td libc - p.offset) (8 * p.len.toNat) =
      memLoad (memStore (memStore m d (c.td libc - p.offset)) (c.rsp - 48) pc)
        p.image (8 * p.len.toNat)) : LoopCopies c libc (d + 8) ps out := by
  let td := c.td libc
  let dst := td - p.offset
  let ret := c.rsp - 48
  have h1 := LoadsKept.store hs d dst
  have h2 := LoadsKept.store ((space_memStore m d dst).trans hs) ret pc
  have step : LoadsKept c.mem m out [(d, 8), (ret, 8), (dst, p.len.toNat)] := (h1.trans h2).trans frame
  have hpair := List.pairwise_cons.mp inv.apart
  have htail := List.pairwise_cons.mp hpair.2
  have hD := inv.targets (List.mem_cons_self : (d, 8) ∈ copyTargets d td (p :: ps))
  have hT := inv.targets (List.mem_cons_of_mem _ (List.mem_cons_self :
    (dst, p.len.toNat) ∈ (dst, p.len.toNat) :: copyTargets (d + 8) td ps))
  have retD := ha.returnSlot _ hD
  have retT := ha.returnSlot _ hT
  have apartSource (q : TlsModule) (hq : q ∈ p :: ps) :
      ∀ x ∈ [(d, 8), (ret, 8), (dst, p.len.toNat)], Apart c.mem q.image q.len.toNat x.1 x.2 := by
    intro x hx
    apply ha.images q (inv.members hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hD))
    · exact List.mem_append_right _ (.head _)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hT))
  have apDT : Apart c.mem d 8 dst p.len.toNat := hpair.1 _ (.head _)
  have slot : memLoad out d 64 = dst := by
    rw [frame d 64 wd.1 (by simpa using apDT),
      h2 d 64 wd.1 (by simpa only [List.mem_singleton, forall_eq] using retD)]
    exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ wd
  have img : memLoad out dst (8 * p.len.toNat) = memLoad c.mem p.image (8 * p.len.toNat) := by
    rw [copied, (h1.trans h2) p.image _ (by simpa using (ok.image_readable (.head _)).1)
      (by
        intro x hx
        simpa using apartSource p (.head _) x (List.mem_append_left [(dst, p.len.toNat)] hx))]
    exact inv.source p (.head _)
  refine ⟨fun _ hx => inv.members (.tail _ hx), fun _ hx => inv.targets (.tail _ (.tail _ hx)),
    htail.2, ?_, ?_⟩
  · intro q hq
    exact (step _ _ (by simpa using (ok.image_readable (.tail _ hq)).1)
      (by simpa using apartSource q (.tail _ hq))).trans (inv.source q (.tail _ hq))
  · intro z later tail
    apply inv.finish z (step.trans later)
    have survives (r : Range) (hr : r = (d, 8) ∨ r = (dst, p.len.toNat)) :
        ∀ x ∈ loopWrites (d + 8) ret td ps ++ c.final libc, Apart c.mem r.1 r.2 x.1 x.2 := by
      intro x hx
      have h : x ∈ copyTargets (d + 8) td ps ++ c.final libc ∨ x = (ret, 8) := by
        rcases List.mem_append.mp hx with hl | hf
        · rcases loopWrites_target hl with ht | he
          · exact .inl (List.mem_append_left _ ht)
          · exact .inr he
        · exact .inl (List.mem_append_right _ hf)
      rcases hr with rfl | rfl
      · rcases h with ht | rfl
        · exact hpair.1 _ (.tail _ ht)
        · exact retD
      · rcases h with ht | rfl
        · exact htail.1 _ ht
        · exact retT
    refine ⟨(later d 64 wd.1 (survives _ (.inl rfl))).trans slot, ?_, tail⟩
    have bytes : 8 * p.len.toNat / 8 = p.len.toNat := by omega
    have he := (later dst (8 * p.len.toNat) (by rw [bytes]; exact ok.2.2.2.2.1.1)
      (by rw [bytes]; exact survives _ (.inr rfl))).trans img
    intro i hi
    have hb := memByte_of_memLoad_eq he i (by simpa using hi)
    apply memLoad_congr
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa using hb

theorem copy_entry (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code) {c : CopyTlsCall}
    (h : CopyTlsOk (π.sym "__libc") img.code c) :
    ∃ w, (copyAt 0 (Fn.__copy_tls.b0 π) c.args c.mem).blockStep img =
        .next (copyAt 3 (Fn.__copy_tls.b3 π) w c.pushed) ∧
      w[3].get 64 = memLoad c.mem (π.sym "__libc" + 16) 64 ∧ w[4].get 64 = c.rsp - 40 ∧
      w[5].get 64 = c.block + 8 ∧ w[12].get 64 = c.td (π.sym "__libc") ∧
      w[13].get 64 = c.block ∧ VM.RegistersPreserved [14, 15, 22, 39, 50, 51, 53] c.args w := by
  obtain ⟨a7, a8, a9, -⟩ := libc_addrs hplaced
  have kp := c.pushed_kept
  have hload (k : BitVec 64) (hk : k ∈ [16, 24, 32, 40]) :
      memLoad c.pushed (π.sym "__libc" + k) 64 = memLoad c.mem (π.sym "__libc" + k) 64 :=
    kp.load (h.libcFields k hk)
      (h.pushesApart _ (List.mem_append_left _ (by simp at hk ⊢; rcases hk with h | h | h | h <;>
        simp [h])))
  have hread (k : BitVec 64) (hk : k ∈ [16, 24, 32, 40]) :
      Readable c.pushed (π.sym "__libc" + k) 8 :=
    kp.readable (h.libcFields k hk)
  have w8 : Writable img.code c.mem (c.args[4].get 64 - 8) 8 :=
    (h.pushes (c.rsp - 8, 8) (by simp [CopyTlsCall.pushes])).1
  have w16 : Writable img.code c.mem (c.args[4].get 64 - 16) 8 :=
    (h.pushes (c.rsp - 16, 8) (by simp [CopyTlsCall.pushes])).1
  have w24 : Writable img.code c.mem (c.args[4].get 64 - 24) 8 :=
    (h.pushes (c.rsp - 24, 8) (by simp [CopyTlsCall.pushes])).1
  have w32 : Writable img.code c.mem (c.args[4].get 64 - 32) 8 :=
    (h.pushes (c.rsp - 32, 8) (by simp [CopyTlsCall.pushes])).1
  have r16 := h.libcFields 16 (by simp)
  have r24 := h.libcFields 24 (by simp)
  have r32 := h.libcFields 32 (by simp)
  refine ⟨?w, ?step, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__copy_tls.b0_eval]
    simp (maxDischargeDepth := 6) only [a7, a8, a9, w8, w16, w24, w32, r16, r24, r32,
      Writable.memStore,
      Readable.memStore, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func hF, Fn.__copy_tls.ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  · show (⟨64, memLoad c.pushed (π.sym "__libc" + 16) 64⟩ : Value).get 64 = _
    rw [hload 16 (by simp)]
    simp [Value.get]
  · show (⟨64, c.args[4].get 64 - 40⟩ : Value).get 64 = _
    simp [Value.get]
  · show (⟨64, c.args[7].get 64 + 8⟩ : Value).get 64 = _
    simp [Value.get]
  · show (⟨64, -memLoad c.pushed (π.sym "__libc" + 32) 64 &&&
      (c.args[7].get 64 + memLoad c.pushed (π.sym "__libc" + 24) 64 - 200)⟩ : Value).get 64 = _
    rw [Value.get_mk64, hload 32 (by simp), hload 24 (by simp)] <;> rfl
  · show (⟨64, c.args[7].get 64⟩ : Value).get 64 = _
    simp [Value.get]
  · program_keep <;> rename_i h <;> cases h <;> rfl

structure LoopAt (libc : BitVec 64) (code : CodeMap) (c : CopyTlsCall) (ps : List TlsModule)
    (d : BitVec 64) (w : CFG.Values Value Reg.count) (m : KernelData) (W : List Range) : Prop where
  head : w[3].get 64 = headOf ps
  rsp : w[4].get 64 = c.rsp - 40
  dtv : w[5].get 64 = d
  td : w[12].get 64 = c.td libc
  block : w[13].get 64 = c.block
  kept : VM.RegistersPreserved [14, 15, 22, 39, 50, 51, 53] c.args w
  mem : KeptApart c.pushed m W
  written : ∀ x ∈ W, x ∈ c.loop libc
  chain : TlsChain c.mem (headOf ps) ps
  modules : ModulesOk code c.mem d (c.rsp - 48) (c.td libc) ps
  fields : ∀ a ∈ fieldsOf ps, a ∈ fieldsOf c.mods
  writes : ∀ x ∈ loopWrites d (c.rsp - 48) (c.td libc) ps, x ∈ c.loop libc

theorem field_load {libc : BitVec 64} {code : CodeMap} {c : CopyTlsCall}
    (h : CopyTlsOk libc code c) {m : KernelData} {W : List Range} (hk : KeptApart c.pushed m W)
    (hW : ∀ x ∈ W, x ∈ c.loop libc) {a : BitVec 64} (ha : a ∈ fieldsOf c.mods)
    (hr : Readable c.mem a 8) : memLoad m a 64 = memLoad c.mem a 64 :=
  (c.pushed_kept.trans hk).load hr fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.pushesApart a (List.mem_append_right _ ha) x hx
    · exact h.loopApart a (List.mem_append_right _ ha) x (hW x hx)

theorem CopyTlsCall.kept_all {c : CopyTlsCall} {m : KernelData} {W : List Range}
    (hk : KeptApart c.pushed m W) : KeptApart c.mem m (c.pushes ++ W) :=
  c.pushed_kept.trans hk

theorem copy_test_exit (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    {w : CFG.Values Value Reg.count} {m : KernelData} (h3 : w[3].get 64 = 0) :
    ∃ w', (copyAt 3 (Fn.__copy_tls.b3 π) w m).blockStep img =
      .next (copyAt 4 (Fn.__copy_tls.b4 π) w' m) ∧ VM.RegistersKeptBut [19] w w' := by
  refine ⟨?w, ?step, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__copy_tls.b3_eval]
    have hz : (!(testFlags (w[3].get 64 &&& w[3].get 64)).ZF.getD false) = false := by
      simp [testFlags, h3]
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func hF, Fn.__copy_tls.ir, Table.reduceGet?, Option.map_some,
      Thread.Outcome.ofOption_some]
    rfl
  case keep => program_kept_but

theorem copy_test_next (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    {w : CFG.Values Value Reg.count} {m : KernelData} (h3 : w[3].get 64 ≠ 0) :
    ∃ w', (copyAt 3 (Fn.__copy_tls.b3 π) w m).blockStep img =
      .next (copyAt 1 (Fn.__copy_tls.b1 π) w' m) ∧ VM.RegistersKeptBut [19] w w' := by
  refine ⟨?w, ?step, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__copy_tls.b3_eval]
    have hz : (!(testFlags (w[3].get 64 &&& w[3].get 64)).ZF.getD false) = true := by
      simpa [testFlags] using h3
    simp only [hz, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hF,
      Fn.__copy_tls.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case keep => program_kept_but

theorem copy_next (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    {w : CFG.Values Value Reg.count} {m : KernelData} (hr : Readable m (w[3].get 64) 8) :
    ∃ w', (copyAt 2 (Fn.__copy_tls.b2 π) w m).blockStep img =
      .next (copyAt 3 (Fn.__copy_tls.b3 π) w' m) ∧
      w'[3].get 64 = memLoad m (w[3].get 64) 64 ∧ VM.RegistersKeptBut [3] w w' := by
  refine ⟨?w, ?step, ?load, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__copy_tls.b2_eval]
    simp only [hr, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func hF,
      Fn.__copy_tls.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case load => exact Value.get_mk64 _
  case keep => program_kept_but

theorem ret_low (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hlow : ∀ x ∈ img.code, x.1.toNat < Memory.userLimit) :
    (π.pc Fn.__copy_tls.code 23).toNat < Memory.userLimit := by
  have := hlow _ (hplaced.instr_bytes (j := 23) (bytes := [0x48]) rfl _
    (mem_codeRange _ [0x48] 0 (by simp)))
  simpa using this

private abbrev MemcpyBound (img : Image KernelData) :=
  PureCallBound img "memcpy" (memcpySpec img.code) fun c => 4 * (c.1[2].get 64).toNat + 28

private theorem countedReturn {t : Thread KernelData} {o : CFG.Output Value KernelData Reg.count}
    (exec : Thread.Exec img t o) (empty : t.stack = []) (budget : Nat) (bound : PrefixBound img t budget)
    {stack : List (Frame KernelData)} {v} (out : Thread.ret img stack o = .next v) :
    ∃ n, n ≤ budget + 1 ∧ StepsN img n (t.withStack stack) v := by
  obtain ⟨u, path, stop⟩ := Semantics.exec_iff.mp exec.instr
  obtain ⟨n, hn⟩ := StepsN.of_reaches path
  have last : u.step img = .done o := stop
  obtain ⟨F, hf⟩ := Thread.step_func last (by simp)
  by_cases inside : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside hf inside] at last
    split at last <;> contradiction
  · rw [Thread.step_last hf inside] at last
    obtain ⟨hs, ret⟩ := Thread.transfer_eq_done last
    have next : (u.withStack (u.stack ++ stack)).step img = .next v := by
      rw [Thread.step_last (t := u.withStack _) hf inside]
      change Thread.transfer img u.fn u.label (u.stack ++ stack) (u.cursor.finish (dialect img.code)) = _
      rw [hs, List.nil_append, ret, Thread.transfer_returned]
      exact out
    have under :=  hn.append stack
    rw [empty, List.nil_append] at under
    exact ⟨n+1, Nat.succ_le_succ (bound n u hn), under.trans (.succ next (.zero v))⟩

private theorem countedPrefix {a b : Thread KernelData} {n cap : Nat}
    (path : StepsN img n a b) (tail : PrefixBound img b cap) : PrefixBound img a (n + cap) := by
  induction path with
  | zero => simpa using tail
  | succ step _ ih =>
    intro k v p
    cases p with
    | zero => omega
    | succ hs rest =>
      cases Thread.Outcome.next.inj (hs.symm.trans step)
      have := ih tail _ _ rest
      omega

private theorem copy_iter_images (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hm : Satisfies img "memcpy" (memcpySpec img.code)) {c : CopyTlsCall}
    (h : CopyTlsOk (π.sym "__libc") img.code c) {p : TlsModule} {ps : List TlsModule}
    {d : BitVec 64} {w : CFG.Values Value Reg.count} {m : KernelData} {W : List Range}
    (hl : LoopAt (π.sym "__libc") img.code c (p :: ps) d w m W) :
    ∃ w' m', Thread.Reaches img (copyAt 3 (Fn.__copy_tls.b3 π) w m)
        (copyAt 3 (Fn.__copy_tls.b3 π) w' m') ∧
      (LoopAt (π.sym "__libc") img.code c ps (d + 8) w' m'
        (W ++ [(d, 8), (c.rsp - 48, 8), (c.td (π.sym "__libc") - p.offset, p.len.toNat)])) ∧
      LoadsKept c.mem m m' [(d, 8), (c.rsp - 48, 8),
        (c.td (π.sym "__libc") - p.offset, p.len.toNat)] ∧
      (c.CopiesApart (π.sym "__libc") → LoopCopies c (π.sym "__libc") d (p :: ps) m →
        LoopCopies c (π.sym "__libc") (d + 8) ps m') ∧
      (MemcpyBound img → ∃ n, n ≤ 48 + 4*p.len.toNat ∧
        StepsN img n (copyAt 3 (Fn.__copy_tls.b3 π) w m) (copyAt 3 (Fn.__copy_tls.b3 π) w' m')) := by
  obtain ⟨-, hne, hrd, himg, hlen, hoff, htail⟩ := hl.chain
  obtain ⟨wd, wr, rr, ri, wdst, aid, ard, hmods⟩ := hl.modules
  have hf (a : BitVec 64) (ha : a ∈ p.fields) : a ∈ fieldsOf c.mods :=
    hl.fields a (List.mem_append_left _ ha)
  have hw0 : (d, 8) ∈ c.loop (π.sym "__libc") := hl.writes _ (by simp [loopWrites])
  have hw1 : (c.rsp - 48, 8) ∈ c.loop (π.sym "__libc") := hl.writes _ (by simp [loopWrites])
  have hw2 : (c.td (π.sym "__libc") - p.offset, p.len.toNat) ∈ c.loop (π.sym "__libc") :=
    hl.writes _ (by simp [loopWrites])
  obtain ⟨w1, s1, k1⟩ := copy_test_next hF (w := w) (m := m) (by rw [hl.head]; exact hne)
  have e3 : w1[3].get 64 = p.addr := by rw [k1.get 3 (by decide) (by decide)]; exact hl.head
  have e4 : w1[4].get 64 = c.rsp - 40 := by rw [k1.get 4 (by decide) (by decide)]; exact hl.rsp
  have e5 : w1[5].get 64 = d := by rw [k1.get 5 (by decide) (by decide)]; exact hl.dtv
  have e12 : w1[12].get 64 = c.td (π.sym "__libc") := by
    rw [k1.get 12 (by decide) (by decide)]; exact hl.td
  have e48 : c.rsp - 40 - 8 = c.rsp - 48 := by bv_omega
  have hk0 := hl.mem
  have hk1 := hk0.trans (KeptApart.store m d (c.td (π.sym "__libc") - p.offset))
  have hk2 := hk1.trans (KeptApart.store (memStore m d (c.td (π.sym "__libc") - p.offset))
    (c.rsp - 48) (π.pc Fn.__copy_tls.code 23))
  have hW1 : ∀ x ∈ W ++ [(d, 8)], x ∈ c.loop (π.sym "__libc") := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl.written x hx
    · rw [List.mem_singleton.mp hx]; exact hw0
  have hW2 : ∀ x ∈ W ++ [(d, 8)] ++ [(c.rsp - 48, 8)], x ∈ c.loop (π.sym "__libc") := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW1 x hx
    · rw [List.mem_singleton.mp hx]; exact hw1
  have rd (k : BitVec 64) (hk : p.addr + k ∈ p.fields) : Readable c.mem (p.addr + k) 8 :=
    hrd _ hk
  have l40 : memLoad m (p.addr + 40) 64 = p.offset := by
    rw [field_load h hk0 hl.written (hf _ (by simp [TlsModule.fields])) (rd 40 (by
      simp [TlsModule.fields])), hoff]
  have l16 : memLoad (memStore m d (c.td (π.sym "__libc") - p.offset)) (p.addr + 16) 64 =
      p.len := by
    rw [field_load h hk1 hW1 (hf _ (by simp [TlsModule.fields])) (rd 16 (by
      simp [TlsModule.fields])), hlen]
  have l8 : memLoad (memStore m d (c.td (π.sym "__libc") - p.offset)) (p.addr + 8) 64 =
      p.image := by
    rw [field_load h hk1 hW1 (hf _ (by simp [TlsModule.fields])) (rd 8 (by
      simp [TlsModule.fields])), himg]
  have l40' : memLoad (memStore m d (c.td (π.sym "__libc") - p.offset)) (p.addr + 40) 64 =
      p.offset := by
    rw [field_load h hk1 hW1 (hf _ (by simp [TlsModule.fields])) (rd 40 (by
      simp [TlsModule.fields])), hoff]
  have r40 : Readable m (p.addr + 40) 8 :=
    (c.kept_all hk0).readable (rd 40 (by simp [TlsModule.fields]))
  have r16 : Readable c.mem (p.addr + 16) 8 := rd 16 (by simp [TlsModule.fields])
  have r8 : Readable c.mem (p.addr + 8) 8 := rd 8 (by simp [TlsModule.fields])
  have wd' : Writable img.code m d 8 := (c.kept_all hk0).writable wd
  have wr' : Writable img.code (memStore m d (c.td (π.sym "__libc") - p.offset)) (c.rsp - 48) 8 :=
    (c.kept_all hk1).writable wr
  obtain ⟨args, hfin, a2, a4, a5, a6, a7, ak⟩ : ∃ args,
      (copyAt 1 (Fn.__copy_tls.b1 π) w1 m).cursor.finish (dialect img.code) =
        .call ⟨.fn "memcpy", args, memStore (memStore m d (c.td (π.sym "__libc") - p.offset))
          (c.rsp - 48) (π.pc Fn.__copy_tls.code 23)⟩
          { size := 0, target := .local 2, kept := #v[], arity := rfl,
            guard := some ⟨64, π.pc Fn.__copy_tls.code 23⟩ } ∧
      args[2].get 64 = p.len ∧ args[4].get 64 = c.rsp - 48 ∧ args[5].get 64 = d + 8 ∧
      args[6].get 64 = p.image ∧ args[7].get 64 = c.td (π.sym "__libc") - p.offset ∧
      VM.RegistersKeptBut [0, 2, 4, 5, 6, 7] w1 args := by
    refine ⟨?a, ?fin, ?_, ?_, ?_, ?_, ?_, ?keep⟩
    case fin =>
      show (Fn.__copy_tls.b1 π).eval (dialect img.code) w1 m = _
      rw [Fn.__copy_tls.b1_eval]
      simp (maxDischargeDepth := 4) only [e3, e4, e5, e12, e48, l40, l16, l8, l40', r40, wd',
        wr', r16, r8, (c.kept_all hk1).readable, Readable.memStore, ↓reduceIte]
      rfl
    case keep => program_kept_but
    all_goals exact Value.get_mk64 _
  have hret : memLoad (memStore (memStore m d (c.td (π.sym "__libc") - p.offset))
      (c.rsp - 48) (π.pc Fn.__copy_tls.code 23)) (c.rsp - 48) 64 = π.pc Fn.__copy_tls.code 23 :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ wr'
  have hk2' := c.kept_all hk2
  have hpre : (memcpySpec img.code).pre (args, memStore (memStore m d
      (c.td (π.sym "__libc") - p.offset)) (c.rsp - 48) (π.pc Fn.__copy_tls.code 23)) args
      (memStore (memStore m d (c.td (π.sym "__libc") - p.offset)) (c.rsp - 48)
        (π.pc Fn.__copy_tls.code 23)) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ak.get 22 (by decide) (by decide), k1.get 22 (by decide) (by decide),
        hl.kept.get 22 (by decide) (by decide)]
      exact h.df
    · rw [a6, a2]; exact hk2'.readable ri
    · rw [a7, a2]; exact hk2'.writable wdst
    · rw [a6, a7, a2]; exact hk2'.apart aid
    · rw [a4]; exact hk2'.readable rr
    · rw [a4, a7, a2]; exact hk2'.apart ard
    · rw [a4, hret]; exact ret_low hplaced h.codeLow
  obtain ⟨t, o, entry, exec, o0, o4, okept, otag, omem, ocopy, oframe⟩ := hm _ _ _ hpre
  let stack : List (Frame KernelData) := [.call "__copy_tls" 2 (some ⟨64, π.pc Fn.__copy_tls.code 23⟩)]
  have enter : (copyAt 1 (Fn.__copy_tls.b1 π) w1 m).blockStep img = .next (t.withStack stack) := by
    rw [Thread.blockStep_of_func hF, hfin, Thread.transfer_call_fn_of _ _ _ _ _ _ _ rfl,
      Thread.enterFn_stack (stack := []) stack, entry]
    rfl
  have hacc : Frame.accepts (some ⟨64, π.pc Fn.__copy_tls.code 23⟩) o.tag = true := by
    rw [otag]
    show Frame.accepts _ (some ⟨64, memLoad _ (args[4].get 64) 64⟩) = true
    rw [a4, hret]
    simp
  have hent : Thread.enter img "__copy_tls" 2 o.values o.store [] =
      some (copyAt 2 (Fn.__copy_tls.b2 π) o.values o.store) := by
    simp [Thread.enter_of_func hF, Fn.__copy_tls.ir, Table.reduceGet?]
  have out : Thread.ret img stack o = .next (copyAt 2 (Fn.__copy_tls.b2 π) o.values o.store) := by
    rw [show stack = _ from rfl, Thread.ret_call_of_accepts hacc, hent]
    rfl
  have r1 := (Thread.Reaches.single enter).trans (exec.splice_next (Thread.enterFn_stack_eq entry) out)
  have hk3 : KeptApart c.pushed o.store (W ++ [(d, 8), (c.rsp - 48, 8),
      (c.td (π.sym "__libc") - p.offset, p.len.toNat)]) := by
    have omem' : KeptApart (memStore (memStore m d (c.td (π.sym "__libc") - p.offset))
        (c.rsp - 48) (π.pc Fn.__copy_tls.code 23)) o.store
        [(args[7].get 64, (args[2].get 64).toNat)] := omem
    rw [a7, a2] at omem'
    exact (hk2.trans omem').mono fun x hx => by simpa using hx
  have hW3 : ∀ x ∈ W ++ [(d, 8), (c.rsp - 48, 8),
      (c.td (π.sym "__libc") - p.offset, p.len.toNat)], x ∈ c.loop (π.sym "__libc") := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · exact hl.written x hx
    · exact hw0
    · exact hw1
    · exact hw2
  have f3 : o.values[3] = w[3] := by
    rw [okept.get 3 (by decide) (by decide), ak.get 3 (by decide) (by decide),
      k1.get 3 (by decide) (by decide)]
  have ra : Readable o.store p.addr 8 :=
    (c.kept_all hk3).readable (hrd p.addr (by simp [TlsModule.fields]))
  obtain ⟨w2, s2, n3, k2⟩ := copy_next hF (w := o.values) (m := o.store)
    (by rw [f3, hl.head]; exact ra)
  have hnext : memLoad o.store p.addr 64 = headOf ps := by
    rw [field_load h hk3 hW3 (hf _ (by simp [TlsModule.fields]))
      (hrd p.addr (by simp [TlsModule.fields]))]
    exact htail.head
  have kk (i : Nat) (hi : i < Reg.count) (hc : (⟨i, hi⟩ : Fin Reg.count) ∈ calleeSaved)
      (h3 : i ≠ 3) (hn : i ∉ [0, 2, 4, 5, 6, 7]) (h19 : i ≠ 19) : w2[i] = w[i] := by
    rw [k2.get i hi (by simpa using h3), okept.get i hi hc, ak.get i hi hn,
      k1.get i hi (by simpa using h19)]
  have frame := oframe
  change LoadsKept _ _ o.store [(args[7].get 64, (args[2].get 64).toNat)] at frame
  rw [a7, a2] at frame
  let dst := c.td (π.sym "__libc") - p.offset
  let pc := π.pc Fn.__copy_tls.code 23
  have copyFrame : LoadsKept c.mem (memStore (memStore m d dst) (c.rsp - 48) pc) o.store
      [(dst, p.len.toNat)] :=
    fun a n low apart => frame a n low fun x hx => hk2'.apart (apart x hx)
  have slot := LoadsKept.store (c.kept_all hl.mem).space d dst
  have ret := LoadsKept.store ((space_memStore m d dst).trans (c.kept_all hl.mem).space)
    (c.rsp - 48) pc
  refine ⟨w2, o.store, Semantics.Reaches.trans (Thread.Reaches.single s1)
    (Semantics.Reaches.trans r1 (Thread.Reaches.single s2)), ?_, (slot.trans ret).trans copyFrame,
    ?images, ?count⟩
  case count =>
    intro budget
    obtain ⟨n, hn, path⟩ := countedReturn exec (Thread.enterFn_stack_eq entry) _
      (budget _ _ _ hpre t entry) out
    have sz : n ≤ (4*(args[2].get 64).toNat + 28) + 1 := hn
    rw [a2] at sz
    have p1 : StepsN img 2 _ _ := StepsN.of_blockStep (F := Fn.__copy_tls.ir π) hF s1
    have p2 : StepsN img 9 _ _ := StepsN.of_blockStep (F := Fn.__copy_tls.ir π) hF enter
    have p3 : StepsN img 1 _ _ := StepsN.of_blockStep (F := Fn.__copy_tls.ir π) hF s2
    exact ⟨2+9+n+1, by omega, ((p1.trans p2).trans path).trans p3⟩
  case images =>
    intro ha hi
    apply copies_next ha hi (c.kept_all hl.mem).space ((c.kept_all hl.mem).writable wd) hl.modules
      copyFrame
    change DestinationInjective _ (args[7].get 64) (args[2].get 64).toNat →
      memLoad o.store _ _ = memLoad _ _ _ at ocopy
    rw [a7, a2, a6] at ocopy
    apply ocopy
    intro x y hx hy ne cell
    rw [hk2'.space]
    exact ha.injective p (hi.members (.head _)) x y hx hy ne cell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk3, hW3, htail.head ▸ htail, hmods,
    fun a ha => hl.fields a (List.mem_append_right _ ha),
    fun x hx => hl.writes x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)))⟩
  · rw [n3, f3, hl.head]; exact hnext
  · rw [k2.get 4 (by decide) (by decide), o4, Value.get_mk64]
    show args[4].get 64 + 8 = _
    rw [a4]; bv_omega
  · rw [k2.get 5 (by decide) (by decide), okept.get 5 (by decide) (by decide), a5]
  · rw [kk 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hl.td
  · rw [kk 13 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hl.block
  · intro i hi
    have kept : ∀ j : Fin Reg.count, j ∈ [14, 15, 22, 39, 50, 51, 53] →
        j ∈ calleeSaved ∧ j.val ≠ 3 ∧ j.val ∉ [0, 2, 4, 5, 6, 7] ∧ j.val ≠ 19 := by decide +kernel
    obtain ⟨hc, h3, hn, h19⟩ := kept i hi
    exact (kk i.val i.isLt hc h3 hn h19).trans (hl.kept i hi)

theorem copy_iter (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hm : Satisfies img "memcpy" (memcpySpec img.code)) {c : CopyTlsCall}
    (h : CopyTlsOk (π.sym "__libc") img.code c) {p : TlsModule} {ps : List TlsModule}
    {d : BitVec 64} {w : CFG.Values Value Reg.count} {m : KernelData} {W : List Range}
    (hl : LoopAt (π.sym "__libc") img.code c (p :: ps) d w m W) :
    ∃ w' m', Thread.Reaches img (copyAt 3 (Fn.__copy_tls.b3 π) w m)
        (copyAt 3 (Fn.__copy_tls.b3 π) w' m') ∧
      LoopAt (π.sym "__libc") img.code c ps (d + 8) w' m'
        (W ++ [(d, 8), (c.rsp - 48, 8), (c.td (π.sym "__libc") - p.offset, p.len.toNat)]) := by
  obtain ⟨w', m', r, inv, _⟩ := copy_iter_images hF hplaced hm h hl
  exact ⟨w', m', r, inv⟩

private theorem copy_loop_images (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hm : Satisfies img "memcpy" (memcpySpec img.code)) {c : CopyTlsCall}
    (h : CopyTlsOk (π.sym "__libc") img.code c) :
    ∀ (ps : List TlsModule) (d : BitVec 64) (w : CFG.Values Value Reg.count) (m : KernelData)
      (W : List Range), LoopAt (π.sym "__libc") img.code c ps d w m W →
    ∃ w' m' W', Thread.Reaches img (copyAt 3 (Fn.__copy_tls.b3 π) w m)
        (copyAt 4 (Fn.__copy_tls.b4 π) w' m') ∧
      w'[4].get 64 = c.rsp - 40 ∧ w'[12].get 64 = c.td (π.sym "__libc") ∧
      w'[13].get 64 = c.block ∧ VM.RegistersPreserved [14, 15, 22, 39, 50, 51, 53] c.args w' ∧
      KeptApart c.pushed m' W' ∧ (∀ x ∈ W', x ∈ c.loop (π.sym "__libc")) ∧
      LoadsKept c.mem m m' (loopWrites d (c.rsp - 48) (c.td (π.sym "__libc")) ps) ∧
      (c.CopiesApart (π.sym "__libc") → LoopCopies c (π.sym "__libc") d ps m →
        ∀ z, LoadsKept c.mem m' z (c.final (π.sym "__libc")) →
          ModulesCopied c.mem z (c.block + 8) (c.td (π.sym "__libc")) c.mods) ∧
      (MemcpyBound img → ∃ n, n ≤ 2 + 48 * ps.length + 4 * (ps.map (·.len.toNat)).sum ∧
        StepsN img n (copyAt 3 (Fn.__copy_tls.b3 π) w m) (copyAt 4 (Fn.__copy_tls.b4 π) w' m'))
  | [], _, w, m, W, hl => by
    obtain ⟨w', s, k⟩ := copy_test_exit hF (w := w) (m := m) (by rw [hl.head]; rfl)
    refine ⟨w', m, W, Thread.Reaches.single s, ?_, ?_, ?_, ?_, hl.mem, hl.written,
      fun _ _ _ _ => rfl, fun _ hi z f => hi.finish z f trivial, fun _ => ⟨2, by decide, StepsN.of_blockStep (F := Fn.__copy_tls.ir π) hF s⟩⟩
    · rw [k.get 4 (by decide) (by decide)]; exact hl.rsp
    · rw [k.get 12 (by decide) (by decide)]; exact hl.td
    · rw [k.get 13 (by decide) (by decide)]; exact hl.block
    · intro i hi
      rw [k i (by simp at hi; rcases hi with h | h | h | h | h | h | h <;> subst h <;> decide)]
      exact hl.kept i hi
  | p :: ps, d, w, m, W, hl => by
    obtain ⟨w', m', s, hl', stepFrame, images, count⟩ := copy_iter_images hF hplaced hm h hl
    obtain ⟨w'', m'', W'', s', e4, e12, e13, ek, em, ew, tailFrame, finish, rest⟩ := copy_loop_images hF hplaced hm h ps (d + 8) w' m' _ hl'
    refine ⟨w'', m'', W'', Semantics.Reaches.trans s s', e4, e12, e13, ek, em, ew, stepFrame.trans tailFrame,
      (fun ha hi => finish ha (images ha hi)), ?_⟩
    intro bound
    obtain ⟨k, hk, pk⟩ := count bound
    obtain ⟨l, hl, pl⟩ := rest bound
    refine ⟨k+l, ?_, pk.trans pl⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem copy_loop (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hm : Satisfies img "memcpy" (memcpySpec img.code)) {c : CopyTlsCall}
    (h : CopyTlsOk (π.sym "__libc") img.code c) :
    ∀ (ps : List TlsModule) (d : BitVec 64) (w : CFG.Values Value Reg.count) (m : KernelData)
      (W : List Range), LoopAt (π.sym "__libc") img.code c ps d w m W →
    ∃ w' m' W', Thread.Reaches img (copyAt 3 (Fn.__copy_tls.b3 π) w m)
        (copyAt 4 (Fn.__copy_tls.b4 π) w' m') ∧
      w'[4].get 64 = c.rsp - 40 ∧ w'[12].get 64 = c.td (π.sym "__libc") ∧
      w'[13].get 64 = c.block ∧ VM.RegistersPreserved [14, 15, 22, 39, 50, 51, 53] c.args w' ∧
      KeptApart c.pushed m' W' ∧ ∀ x ∈ W', x ∈ c.loop (π.sym "__libc") := by
  intro ps d w m W hl
  obtain ⟨w', m', W', r, e4, e12, e13, ek, em, ew, _⟩ :=
    copy_loop_images hF hplaced hm h ps d w m W hl
  exact ⟨w', m', W', r, e4, e12, e13, ek, em, ew⟩

theorem CopyTlsCall.pushed_loads {libc : BitVec 64} {code : CodeMap} {c : CopyTlsCall}
    (h : CopyTlsOk libc code c) :
    memLoad c.pushed (c.rsp - 32) 64 = c.args[3].get 64 ∧
      memLoad c.pushed (c.rsp - 24) 64 = c.args[5].get 64 ∧
      memLoad c.pushed (c.rsp - 16) 64 = c.args[12].get 64 ∧
      memLoad c.pushed (c.rsp - 8) 64 = c.args[13].get 64 := by
  obtain ⟨s8, s16, s24⟩ := h.savedApart
  have w (k : BitVec 64) (hk : (c.rsp - k, 8) ∈ c.pushes) : Writable code c.mem (c.rsp - k) 8 :=
    (h.pushes _ hk).1
  have r (k : BitVec 64) (hk : (c.rsp - k, 8) ∈ c.pushes) :
      (c.rsp - k).toNat + 64 / 8 ≤ Memory.userLimit := (h.pushes _ hk).2.1
  have ap (a b : BitVec 64) (hab : Apart c.mem a 8 b 8) {m : KernelData}
      (hs : Memory.space m = Memory.space c.mem) : Apart m a (64 / 8) b (64 / 8) :=
    Apart.of_space hs hab
  let m1 := memStore c.mem (c.rsp - 8) (c.args[13].get 64)
  let m2 := memStore m1 (c.rsp - 16) (c.args[12].get 64)
  let m3 := memStore m2 (c.rsp - 24) (c.args[5].get 64)
  have k1 : KeptApart c.mem m1 _ := KeptApart.store c.mem (c.rsp - 8) (c.args[13].get 64)
  have k2 := k1.trans (KeptApart.store m1 (c.rsp - 16) (c.args[12].get 64))
  have k3 := k2.trans (KeptApart.store m2 (c.rsp - 24) (c.args[5].get 64))
  have hp : c.pushed = memStore m3 (c.rsp - 32) (c.args[3].get 64) := rfl
  rw [hp]
  refine ⟨memLoad_memStore_kernel _ _ _ (by decide) (by decide) _
    (k3.writable (w 32 (by simp [CopyTlsCall.pushes]))), ?_, ?_, ?_⟩
  · rw [memLoad_memStore_apart_kernel m3 _ (r 24 (by simp [CopyTlsCall.pushes]))
      (ap _ _ (s24 (c.rsp - 24) (by simp) (c.rsp - 32, 8) (by simp)) k3.space)]
    exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _
      (k2.writable (w 24 (by simp [CopyTlsCall.pushes])))
  · rw [memLoad_memStore_apart_kernel m3 _ (r 16 (by simp [CopyTlsCall.pushes]))
      (ap _ _ (s16 (c.rsp - 16) (by simp) (c.rsp - 32, 8) (by simp)) k3.space),
      memLoad_memStore_apart_kernel m2 _ (r 16 (by simp [CopyTlsCall.pushes]))
      (ap _ _ (s16 (c.rsp - 16) (by simp) (c.rsp - 24, 8) (by simp)) k2.space)]
    exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _
      (k1.writable (w 16 (by simp [CopyTlsCall.pushes])))
  · rw [memLoad_memStore_apart_kernel m3 _ (r 8 (by simp [CopyTlsCall.pushes]))
      (ap _ _ (s8 (c.rsp - 8) (by simp) (c.rsp - 32, 8) (by simp)) k3.space),
      memLoad_memStore_apart_kernel m2 _ (r 8 (by simp [CopyTlsCall.pushes]))
      (ap _ _ (s8 (c.rsp - 8) (by simp) (c.rsp - 24, 8) (by simp)) k2.space),
      memLoad_memStore_apart_kernel m1 _ (r 8 (by simp [CopyTlsCall.pushes]))
      (ap _ _ (s8 (c.rsp - 8) (by simp) (c.rsp - 16, 8) (by simp)) k1.space)]
    exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _
      (w 8 (by simp [CopyTlsCall.pushes]))

theorem copy_exit (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code) {c : CopyTlsCall}
    (h : CopyTlsOk (π.sym "__libc") img.code c) {w : CFG.Values Value Reg.count}
    {m : KernelData} {W : List Range} (hw4 : w[4].get 64 = c.rsp - 40)
    (hw12 : w[12].get 64 = c.td (π.sym "__libc")) (hw13 : w[13].get 64 = c.block)
    (hkept : VM.RegistersPreserved [14, 15, 22, 39, 50, 51, 53] c.args w)
    (hk : KeptApart c.pushed m W) (hW : ∀ x ∈ W, x ∈ c.loop (π.sym "__libc")) :
    ∃ o, (copyAt 4 (Fn.__copy_tls.b4 π) w m).blockStep img = .done o ∧
      CopyTlsReturned (π.sym "__libc") c o ∧ LoadsKept c.mem m o.store (c.final (π.sym "__libc")) := by
  have a26 := (libc_addrs hplaced).2.2.2
  have hall := c.kept_all hk
  have rcnt : Readable c.mem (π.sym "__libc" + 40) 8 := h.libcFields 40 (by simp)
  have lcnt : memLoad m (π.sym "__libc" + 40) 64 = memLoad c.mem (π.sym "__libc" + 40) 64 :=
    hall.load rcnt fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.pushesApart _ (by simp) x hx
      · exact h.loopApart _ (by simp) x (hW x hx)
  have e8 : c.rsp - 40 + 8 = c.rsp - 32 := by bv_omega
  have e16 : c.rsp - 40 + 16 = c.rsp - 24 := by bv_omega
  have e24 : c.rsp - 40 + 24 = c.rsp - 16 := by bv_omega
  have e32 : c.rsp - 40 + 32 = c.rsp - 8 := by bv_omega
  have e40 : c.rsp - 40 + 40 = c.rsp := by bv_omega
  have e48 : c.rsp - 40 + 48 = c.rsp + 8 := by bv_omega
  have wdtv : Writable img.code m c.block 8 := hall.writable h.dtv
  have wlink : Writable img.code m (c.td (π.sym "__libc") + 8) 8 := hall.writable h.dtvLink
  have rp (k : BitVec 64) (hk : (c.rsp - k, 8) ∈ c.pushes) : Readable m (c.rsp - k) 8 :=
    hall.readable (h.pushes _ hk).2
  have r32 := rp 32 (by simp [CopyTlsCall.pushes])
  have r24 := rp 24 (by simp [CopyTlsCall.pushes])
  have r16 := rp 16 (by simp [CopyTlsCall.pushes])
  have r8 := rp 8 (by simp [CopyTlsCall.pushes])
  have rret : Readable m c.rsp 8 := hall.readable h.ret
  have hk2 : KeptApart c.pushed
      (memStore (memStore m c.block (memLoad c.mem (π.sym "__libc" + 40) 64))
        (c.td (π.sym "__libc") + 8) c.block) (W ++ c.final (π.sym "__libc")) :=
    ((hk.trans (KeptApart.store _ _ _)).trans (KeptApart.store _ _ _)).mono fun x hx => by
      simpa [CopyTlsCall.final] using hx
  have hW2 : ∀ x ∈ W ++ c.final (π.sym "__libc"),
      x ∈ c.loop (π.sym "__libc") ∨ x ∈ c.final (π.sym "__libc") := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (hW x hx)
    · exact .inr hx
  have saved (a : BitVec 64) (ha : a ∈ c.saved) (hr : Readable c.mem a 8) :
      memLoad (memStore (memStore m c.block (memLoad c.mem (π.sym "__libc" + 40) 64))
        (c.td (π.sym "__libc") + 8) c.block) a 64 = memLoad c.pushed a 64 :=
    hk2.load (c.pushed_kept.readable hr) fun x hx => Apart.of_space c.pushed_kept.space (by
      rcases hW2 x hx with hx | hx
      · exact h.loopApart a (List.mem_append_left _ (List.mem_append_right _ ha)) x hx
      · exact h.finalApart a ha x hx)
  have hpret : memLoad c.pushed c.rsp 64 = memLoad c.mem c.rsp 64 :=
    c.pushed_kept.load h.ret fun x hx => h.pushesApart _ (by simp) x hx
  refine ⟨?o, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter hF, Fn.__copy_tls.b4_eval]
    simp (maxDischargeDepth := 4) only [a26, hw4, hw12, hw13, e8, e16, e24, e32, e40, e48, lcnt,
      Readable.memStore, Writable.memStore, hall.readable rcnt,
      wdtv, wlink, r32, r24, r16, r8, rret, saved c.rsp (by simp [CopyTlsCall.saved]) h.ret,
      hpret, h.retLow, true_and, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  obtain ⟨p3, p5, p12, p13⟩ := c.pushed_loads h
  have sv (a : BitVec 64) (ha : a ∈ c.saved) (k : Nat) (hk : k < Reg.count)
      (hv : memLoad c.pushed a 64 = c.args[k].get 64)
      (hw : c.args[k] = ⟨64, c.args[k].get 64⟩) (hr : Readable c.mem a 8) :
      (⟨64, memLoad (memStore (memStore m c.block (memLoad c.mem (π.sym "__libc" + 40) 64))
        (c.td (π.sym "__libc") + 8) c.block) a 64⟩ : Value) = c.args[k] := by
    rw [saved a ha hr, hv, ← hw]
  have rs (k : BitVec 64) (hk : (c.rsp - k, 8) ∈ c.pushes) : Readable c.mem (c.rsp - k) 8 :=
    (h.pushes _ hk).2
  have hwide (i : Nat) (hi : i < Reg.count) (hm : (⟨i, hi⟩ : Fin Reg.count) ∈ [3, 5, 12, 13]) :
      c.args[i] = ⟨64, c.args[i].get 64⟩ := h.wide ⟨i, hi⟩ hm
  have wl1 : Writable img.code (memStore m c.block (memLoad c.mem (π.sym "__libc" + 40) 64))
      (c.td (π.sym "__libc") + 8) 8 := wlink.memStore _ _
  refine ⟨⟨rfl, rfl, ?kept, rfl, ?cnt, ?link, ?frame⟩, ?loads⟩
  case loads => exact (LoadsKept.store hall.space _ _).trans (LoadsKept.store (by simpa using hall.space) _ _)
  case kept =>
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sv _ (by simp [CopyTlsCall.saved]) 3 (by decide) p3 (hwide 3 _ (by decide))
        (rs 32 (by simp [CopyTlsCall.pushes]))
    · exact sv _ (by simp [CopyTlsCall.saved]) 5 (by decide) p5 (hwide 5 _ (by decide))
        (rs 24 (by simp [CopyTlsCall.pushes]))
    · exact sv _ (by simp [CopyTlsCall.saved]) 12 (by decide) p12 (hwide 12 _ (by decide))
        (rs 16 (by simp [CopyTlsCall.pushes]))
    · exact sv _ (by simp [CopyTlsCall.saved]) 13 (by decide) p13 (hwide 13 _ (by decide))
        (rs 8 (by simp [CopyTlsCall.pushes]))
    · exact hkept 14 (by decide)
    · exact hkept 15 (by decide)
    · exact hkept 22 (by decide)
    · exact hkept 39 (by decide)
    · exact hkept 50 (by decide)
    · exact hkept 51 (by decide)
    · exact hkept 53 (by decide)
  case cnt =>
    show memLoad (memStore _ (c.td (π.sym "__libc") + 8) c.block) c.block 64 = _
    rw [memLoad_memStore_apart_kernel _ _ h.dtv.1
      (Apart.of_space (by simp [hall.space]) h.finalPair)]
    exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ wdtv
  case link => exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ wl1
  case frame =>
    refine ((hall.trans (KeptApart.store _ _ _)).trans (KeptApart.store _ _ _)).mono ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    simp only [CopyTlsCall.final, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with ((hx | hx) | hx) | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (hW x hx))
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)

end Proof

private theorem copyTls_run (img : Image KernelData) (π : Placement)
    (hF : img.func "__copy_tls" = some (Fn.__copy_tls.ir π))
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hm : Satisfies img "memcpy" (memcpySpec img.code)) (c : CopyTlsCall)
    (hok : CopyTlsOk (π.sym "__libc") img.code c) :
    ∃ t o, Thread.enterFn img "__copy_tls" c.args c.mem [] = some t ∧ Thread.Exec img t o ∧
      (copyTlsSpec (π.sym "__libc") img.code).post c o ∧
      (MemcpyBound img → PrefixBound img t (48*c.ctxSize + 32)) := by
  obtain ⟨w, s0, h3, h4, h5, h12, h13, hk⟩ := copy_entry hF hplaced hok
  have hl : LoopAt (π.sym "__libc") img.code c c.mods (c.block + 8) w c.pushed [] :=
    { head := by rw [h3]; exact hok.chain.head
      rsp := h4
      dtv := h5
      td := h12
      block := h13
      kept := hk
      mem := KeptApart.refl _ _
      written := by simp
      chain := hok.chain.head ▸ hok.chain
      modules := hok.modules
      fields := fun _ ha => ha
      writes := fun _ hx => hx }
  obtain ⟨w', m', W', r, e4, e12, e13, ek, emem, eW, loopFrame, finish, count⟩ := copy_loop_images hF hplaced hm hok _ _ _ _ _ hl
  obtain ⟨o, hdone, hpost, frame⟩ := copy_exit hF hplaced hok e4 e12 e13 ek emem eW
  refine ⟨_, o, (Thread.enterFn_of_func hF c.args c.mem []).trans
    (Thread.enter_of_blocks hF rfl c.args c.mem []),
    Thread.Reaches.exec (Semantics.Reaches.trans (Thread.Reaches.single s0) r) (.done hdone), ⟨hpost,
    fun ha => finish ha (copies_start hok ha) _ frame, ((pushed_loads_kept c).trans loopFrame).trans frame⟩, ?_⟩
  intro hb
  obtain ⟨k, hk, pk⟩ := count hb
  have first : StepsN img 14 _ _ := StepsN.of_blockStep (F := Fn.__copy_tls.ir π) hF s0
  have tail := VM.prefixBound_of_block (t := copyAt 4 (Fn.__copy_tls.b4 π) w' m') hF (b := 0)
    fun u hu => by rw [hdone] at hu; contradiction
  have bound : PrefixBound img _ (14 + k + 10) := countedPrefix (first.trans pk) tail
  intro n u path
  have hn := bound n u path
  unfold CopyTlsCall.ctxSize
  omega

@[vm_spec "__copy_tls"]
theorem copyTls_satisfies (img : Image KernelData) (π : Placement)
    (h : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, π⟩)
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (_hlinked : copyTlsEnv.Linked π img.code) (henv : copyTlsEnv.Holds img π) :
    Satisfies img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code) := by
  rintro c _ _ ⟨rfl, rfl, hok⟩
  obtain ⟨t,o,ent,exec,post,_⟩ := copyTls_run img π (Image.func_of_entry h) hplaced henv.1 c hok
  exact ⟨t,o,ent,exec,post⟩

def copyTlsStoreFrameSpec (libc : BitVec 64) (code : CodeMap) : FnSpec KernelData :=
  { copyTlsSpec libc code with
    post := fun c o => (copyTlsSpec libc code).post c o ∧
      StoreFrame c.mem o.store (c.pushes ++ c.loop libc ++ c.final libc) }

theorem copyTls_satisfies_storeFrame (img : Image KernelData) (π : Placement)
    (h : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, π⟩)
    (hplaced : Fn.__copy_tls.code.Placed π img.code)
    (hlinked : copyTlsEnv.Linked π img.code) (henv : copyTlsEnv.Holds img π) :
    Satisfies img "__copy_tls" (copyTlsStoreFrameSpec (π.sym "__libc") img.code) := by
  intro c args m pre
  obtain ⟨t, o, enter, run, post⟩ := copyTls_satisfies img π h hplaced hlinked henv c args m pre
  refine ⟨t, o, enter, run, post, .of_keptApart post.1.2.2.2.2.2.2 post.2.2 ?_⟩
  rw [VM.exec_nextPage run, Thread.enterFn_store enter, pre.2.1]

theorem copyTls_bounded (img : Image KernelData) (π πm : Placement)
    (entry : img.entry "__copy_tls" = some ⟨Fn.__copy_tls.fn, π⟩)
    (placed : Fn.__copy_tls.code.Placed π img.code)
    (memcpy : img.entry "memcpy" = some ⟨Memcpy.Generated.Fn.memcpy.fn, πm⟩) :
    PureCallBound img "__copy_tls" (copyTlsSpec (π.sym "__libc") img.code) (fun c => 48*c.ctxSize + 32) := by
  rintro c _ _ ⟨rfl,rfl,h⟩ t ht
  obtain ⟨_,_,ent,_,_,bound⟩ := copyTls_run img π (Image.func_of_entry entry) placed
    (memcpy_satisfies img πm memcpy) c h
  cases Option.some.inj (ent.symm.trans ht)
  exact bound (memcpy_bounded img πm memcpy)

end LinuxUserProofs.Musl
