import X86Proofs.VM.CallSite
import LinuxUserProofs.VM.CallContract
import LinuxUserProofs.Musl.CopyTls

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Loader

def PointersAt (m : KernelData) (p : BitVec 64) (ptrs : List (BitVec 64)) : Prop :=
  Readable m p (8 * (ptrs.length + 1)) ∧
    (∀ i (hi : i < ptrs.length), ptrs[i] ≠ 0 ∧
      memLoad m (p + BitVec.ofNat 64 (8 * i)) 64 = ptrs[i]) ∧
    memLoad m (p + BitVec.ofNat 64 (8 * ptrs.length)) 64 = 0

def CStringAt (m : KernelData) (p : BitVec 64) (bytes : List UInt8) : Prop :=
  Readable m p (bytes.length + 1) ∧
    (∀ i (hi : i < bytes.length), bytes[i] ≠ 0 ∧
      memLoad m (p + BitVec.ofNat 64 i) 8 = BitVec.ofNat 8 bytes[i].toNat) ∧
    memLoad m (p + BitVec.ofNat 64 bytes.length) 8 = 0

def AuxvAt (m : KernelData) (p : BitVec 64) (aux : List (Nat × Nat)) : Prop :=
  Readable m p (16 * aux.length + 8) ∧
    (∀ i (hi : i < aux.length), aux[i].1 ≠ 0 ∧ aux[i].1 < 2 ^ 64 ∧ aux[i].2 < 2 ^ 64 ∧
      memLoad m (p + BitVec.ofNat 64 (16 * i)) 64 = BitVec.ofNat 64 aux[i].1 ∧
      memLoad m (p + BitVec.ofNat 64 (16 * i + 8)) 64 = BitVec.ofNat 64 aux[i].2) ∧
    memLoad m (p + BitVec.ofNat 64 (16 * aux.length)) 64 = 0

def AUX_CNT : Nat := 38

def AT_SYSINFO : Nat := 32

def auxValue (aux : List (Nat × Nat)) (key : Nat) : Nat :=
  ((aux.filter fun e => e.1 = key).getLast?.map Prod.snd).getD 0

def auxArray (aux : List (Nat × Nat)) : List (BitVec 64) :=
  (List.range AUX_CNT).map fun k => BitVec.ofNat 64 (auxValue aux k)

def LibcSecure (aux : List (Nat × Nat)) : Prop :=
  ¬(auxValue aux AT_UID = auxValue aux AT_EUID ∧ auxValue aux AT_GID = auxValue aux AT_EGID ∧
    auxValue aux AT_SECURE = 0)

instance (aux : List (Nat × Nat)) : Decidable (LibcSecure aux) :=
  inferInstanceAs (Decidable (¬_))

structure HookFootprint where
  frame : Nat
  writes : List Range
  reads : List (BitVec 64 × BitVec 64)

def HookFootprint.writesAt (h : HookFootprint) (rsp : BitVec 64) : List Range :=
  (rsp - BitVec.ofNat 64 h.frame, h.frame) :: h.writes

def HookFootprint.StackApart (h : HookFootprint) (m : KernelData) (rsp : BitVec 64) : Prop :=
  (∀ w ∈ h.writes, Apart m (rsp - BitVec.ofNat 64 h.frame) (h.frame + 8) w.1 w.2) ∧
    ∀ r ∈ h.reads, Apart m (rsp - BitVec.ofNat 64 h.frame) (h.frame + 8) r.1 8

theorem HookFootprint.StackApart.of_kept {h : HookFootprint} {m₀ m : KernelData} {rsp : BitVec 64}
    {ws : List Range} (sep : h.StackApart m₀ rsp) (kept : KeptApart m₀ m ws) : h.StackApart m rsp := by
  obtain ⟨⟨_, rfl⟩, _⟩ := kept
  exact sep

def arrayFnSpec (code : CodeMap) (h : HookFootprint) : FnSpec KernelData where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ args[22].get 1 = 0 ∧
    (args[4].get 64 + 8).toNat % 16 = 0 ∧
    Readable m (args[4].get 64) 8 ∧ (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit ∧
    (∀ w ∈ h.writesAt (args[4].get 64), Readable m w.1 w.2 ∧ Writable code m w.1 w.2) ∧
    (∀ r ∈ h.reads, Readable m r.1 8 ∧ memLoad m r.1 64 = r.2) ∧
    RegsWide Activation.calleeSavedNumbers args ∧ h.StackApart m (args[4].get 64)
  post c o := o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    KeptApart c.2 o.store (h.writesAt (c.1[4].get 64))

structure HookEffects where
  observe : KernelData → Nat
  applyHook : BitVec 64 → Nat → Nat

def HookEffects.spec (E : HookEffects) (addr : BitVec 64) (code : CodeMap)
    (h : HookFootprint) : FnSpec KernelData :=
  { arrayFnSpec code h with post := fun c o =>
      (arrayFnSpec code h).post c o ∧ E.observe o.store = E.applyHook addr (E.observe c.2) }

def HookEffects.initResult (E : HookEffects) (init : BitVec 64) (entries : List (BitVec 64))
    (initial : Nat) : Nat :=
  entries.foldl (fun state addr => E.applyHook addr state) (E.applyHook init initial)

def HookArrayAt (img : Image KernelData) (m : KernelData) (start stop : BitVec 64)
    (entries : List (BitVec 64)) (spec : BitVec 64 → FnSpec KernelData) : Prop :=
  stop = start + BitVec.ofNat 64 (8 * entries.length) ∧
    Readable m start (8 * entries.length) ∧
    ∀ i (hi : i < entries.length), memLoad m (start + BitVec.ofNat 64 (8 * i)) 64 = entries[i] ∧
      entries[i].toNat < Memory.userLimit ∧ ∃ g, img.fnAt entries[i] = some g ∧
        Satisfies img g (spec entries[i])

theorem HookArrayAt.mono {img : Image KernelData} {m : KernelData} {start stop : BitVec 64}
    {entries : List (BitVec 64)} {spec spec' : BitVec 64 → FnSpec KernelData}
    (h : HookArrayAt img m start stop entries spec)
    (weaker : ∀ a g, Satisfies img g (spec a) → Satisfies img g (spec' a)) :
    HookArrayAt img m start stop entries spec' :=
  ⟨h.1, h.2.1, fun i hi => let ⟨w, low, g, at_, sat⟩ := h.2.2 i hi; ⟨w, low, g, at_, weaker _ g sat⟩⟩

def InitArrayAt (img : Image KernelData) (code : CodeMap) (m : KernelData) (start stop : BitVec 64)
    (entries : List (BitVec 64)) (h : HookFootprint) : Prop :=
  HookArrayAt img m start stop entries fun _ => arrayFnSpec code h

def FiniArrayAt (img : Image KernelData) (code : CodeMap) (m : KernelData) (start stop : BitVec 64)
    (entries : List (BitVec 64)) (h : HookFootprint) : Prop :=
  InitArrayAt img code m start stop entries h

theorem HookArrayAt.initArrayAt {img : Image KernelData} {code : CodeMap} {m : KernelData}
    {start stop : BitVec 64} {entries : List (BitVec 64)} {h : HookFootprint} {E : HookEffects}
    (arr : HookArrayAt img m start stop entries fun a => E.spec a code h) :
    InitArrayAt img code m start stop entries h :=
  arr.mono fun _ _ sat => sat.mono id (fun _ _ _ pre => pre) (fun _ _ post => post.1)

def HookFootprint.traversalWrites (h : HookFootprint) (rsp : BitVec 64) : List Range :=
  [(rsp - 8, 8), (rsp - 16, 8), (rsp - 32, 8)] ++ h.writesAt (rsp - 32)

structure MainSpec where
  pre : CFG.Values Value Reg.count → KernelData → Prop
  post : CFG.Values Value Reg.count → KernelData → CFG.Output Value KernelData Reg.count →
    List (KernelState × Decision) → Prop
  exit : CFG.Values Value Reg.count → KernelData → Tid → Thread KernelData →
    List (KernelState × Decision) → Prop

  size : CFG.Values Value Reg.count → KernelData → Nat

def MainSpec.toCallsSpec (M : MainSpec) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  size c := M.size c.1 c.2
  pre c args m := args = c.1 ∧ m = c.2 ∧ M.pre args m
  post c o rs := M.post c.1 c.2 o rs
  exit c tid u rs := M.exit c.1 c.2 tid u rs

def MainReturned (code : CodeMap) (args : CFG.Values Value Reg.count) (m : KernelData)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  o.tag = some ⟨64, memLoad m (args[4].get 64) 64⟩ ∧
  o.values[4] = ⟨64, args[4].get 64 + 8⟩ ∧
  Readable o.store (args[4].get 64) 8 ∧ Writable code o.store (args[4].get 64) 8

def BytesKeptApart (m₀ m : KernelData) (writes : List Range) : Prop :=
  Memory.space m = Memory.space m₀ ∧
    ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit → (∀ w ∈ writes, Apart m₀ a 8 w.1 w.2) →
      memLoad m a 64 = memLoad m₀ a 64

def UnmappedKept (m₀ m : KernelData) : Prop :=
  Memory.space m = Memory.space m₀ ∧ m.backing.nextPage = m₀.backing.nextPage ∧
    ∀ page off, off < BackingStore.pageSize →
      (∀ a, Memory.location (Memory.space m₀) a ≠ some (page, off)) →
      m.backing.read page off = m₀.backing.read page off

theorem UnmappedKept.refl (m : KernelData) : UnmappedKept m m :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem UnmappedKept.trans {a b c : KernelData} (h : UnmappedKept a b) (h' : UnmappedKept b c) :
    UnmappedKept a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun page off bounded none =>
    (h'.2.2 page off bounded (by rw [h.1]; exact none)).trans (h.2.2 page off bounded none)⟩

def UnmappedKeptAllocating (m₀ m : KernelData) : Prop :=
  m₀.backing.nextPage ≤ m.backing.nextPage ∧
    ∀ page off, page < m₀.backing.nextPage → off < BackingStore.pageSize →
      (∀ a, Memory.location (Memory.space m₀) a ≠ some (page, off)) →
      m.backing.read page off = m₀.backing.read page off

theorem UnmappedKept.allocating {m₀ m : KernelData} (h : UnmappedKept m₀ m) :
    UnmappedKeptAllocating m₀ m :=
  ⟨Nat.le_of_eq h.2.1.symm, fun page off _ bounded none => h.2.2 page off bounded none⟩

def KeptApart.AfterTimers (m₀ m : KernelData) (ws : List Range) : Prop :=
  ∃ b, KeptApart m₀ b ws ∧ VM.TimersExpired b m

theorem KeptApart.AfterTimers.current {m₀ m ws} (h : KeptApart.AfterTimers m₀ m ws) :
    m.current = m₀.current := by
  obtain ⟨_, ⟨⟨_, rfl⟩, _⟩, times⟩ := h
  exact (VM.TimersExpired.memory times).2.2.1

theorem KeptApart.afterTimers {m₀ m ws} (h : KeptApart m₀ m ws) : KeptApart.AfterTimers m₀ m ws :=
  ⟨m, h, .refl _⟩

theorem KeptApart.AfterTimers.store {a b ws} (h : KeptApart.AfterTimers a b ws)
    (p v : BitVec 64) : KeptApart.AfterTimers a (memStore b p v) (ws ++ [(p, 8)]) := by
  obtain ⟨base, frame, times⟩ := h
  refine ⟨memStore base p v, frame.trans (KeptApart.store base p v), ?_⟩
  apply times.mapKernel (fun k => memStore k p v)
  · intro k
    obtain ⟨backing, eq⟩ := memStore_kernel_eq k p v
    rw [eq]
  · intro k f st d tm
    exact ⟨tm, VM.memStore_expiredKernel k f st d tm p v⟩

theorem KeptApart.AfterTimers.bytes {m₀ m ws} (h : KeptApart.AfterTimers m₀ m ws) :
    BytesKeptApart m₀ m ws := by
  obtain ⟨b, frame, times⟩ := h
  refine VM.ExpiryKeeps.along (P := fun k => BytesKeptApart m₀ k ws) ?_ times ⟨frame.space, frame.2⟩
  intro k file opened state deadline time _ _ _ prior
  exact prior

example (args : CFG.Values Value Reg.count) :
    let M : MainSpec := ⟨fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ _ => False,
      fun _ k => k.openFiles.openFiles.size⟩
    M.toCallsSpec.size (args, {}) = 0 ∧ M.toCallsSpec.size (args, VM.Sanity.armedTimerKernel) = 1 := by
  exact ⟨rfl, rfl⟩

example {code} {args : CFG.Values Value Reg.count} {m : KernelData}
    {o : CFG.Output Value KernelData Reg.count} (h : o.tag ≠ some ⟨64, memLoad m (args[4].get 64) 64⟩) :
    ¬MainReturned code args m o := fun hr => h hr.1

example (args : CFG.Values Value Reg.count) (h : args[5] = ⟨32, 0⟩) :
    ¬RegsWide Activation.calleeSavedNumbers args := by
  intro wide
  have := wide.get (r := 5) (by decide) (by decide)
  rw [h] at this
  cases this

example {m : KernelData} {h : HookFootprint} {rsp : BitVec 64} {cell} (hf : h.frame = 16)
    (hw : (rsp - 8, 1) ∈ h.writes)
    (mapped : Memory.location (Memory.space m) (rsp - 8).toNat = some cell) :
    ¬h.StackApart m rsp := by
  intro sep
  have slot : rsp - BitVec.ofNat 64 h.frame + BitVec.ofNat 64 8 = rsp - 8 := by
    rw [hf]; bv_omega
  have located : Memory.location (Memory.space m)
      (rsp - BitVec.ofNat 64 h.frame + BitVec.ofNat 64 8).toNat = some cell := by
    rw [slot]; exact mapped
  have first : Memory.location (Memory.space m) (rsp - 8 + BitVec.ofNat 64 0).toNat = some cell := by
    simpa only [BitVec.add_zero] using mapped
  exact sep.1 _ hw 8 (by omega) 0 Nat.one_pos cell located first

example : auxValue [(AT_UID, 5), (AT_UID, 7), (AT_GID, 3)] AT_UID = 7 ∧
    auxValue [(AT_UID, 5)] AT_SECURE = 0 := by decide

theorem libcSecure_auxv (e : Executable) (l : Launch) (bias random execfn platform : Nat) :
    LibcSecure (auxv e l bias random execfn platform) ↔
      ¬(l.uid = l.euid ∧ l.gid = l.egid ∧ l.secure = false) := by
  simp [LibcSecure, auxValue, auxv, AT_UID, AT_EUID, AT_GID, AT_EGID, AT_SECURE, AT_MINSIGSTKSZ,
    AT_HWCAP, AT_PAGESZ, AT_CLKTCK, AT_PHDR, AT_PHENT, AT_PHNUM, AT_BASE, AT_FLAGS, AT_ENTRY,
    AT_RANDOM, AT_HWCAP2, AT_EXECFN, AT_PLATFORM, AT_RSEQ_FEATURE_SIZE, AT_RSEQ_ALIGN,
    UInt32.toNat_inj]

theorem libc_secure_classifies_setid (e : Executable) (l : Launch) (b r x p : Nat)
    (h : l.secure = true) :
    LibcSecure (auxv e l b r x p) := by
  rw [libcSecure_auxv]; simp [h]

theorem libc_secure_classifies_uid (e : Executable) (l : Launch) (b r x p : Nat)
    (h : l.uid ≠ l.euid) :
    LibcSecure (auxv e l b r x p) := by
  rw [libcSecure_auxv]; simp [h]

theorem libc_secure_classifies_plain (e : Executable) (l : Launch) (b r x p : Nat)
    (hu : l.uid = l.euid) (hg : l.gid = l.egid)
    (hs : l.secure = false) : ¬LibcSecure (auxv e l b r x p) := by
  rw [libcSecure_auxv]; simp [hu, hg, hs]

example : (auxArray [(AT_PAGESZ, 4096)]).length = AUX_CNT ∧
    (auxArray [(AT_PAGESZ, 4096)])[AT_PAGESZ]? = some 4096 := by decide

end LinuxUserProofs.Musl
