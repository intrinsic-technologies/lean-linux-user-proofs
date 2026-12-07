import LinuxUserProofs.Musl.InitLibc.SecurePoll

namespace LinuxUserProofs.Musl.InitLibcCall
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

structure OpenPrefix (c : InitLibcCall) (s : InitLibcSyms) (kp : KernelData) (i : Nat)
    (opens : List (KernelState × Decision)) (last : KernelData) : Prop where
  history : SecureOpens s kp opens last
  ready : ∀ r ∈ opens, SecureOpenAt s r.1.external
  modes : c.OpenModes kp opens
  count : opens.length = ((List.range i).filter (fun j => c.Nval kp j)).length

private theorem SecureOpens.append {s : InitLibcSyms} {before middle last : KernelData}
    {xs ys : List (KernelState × Decision)} (first : SecureOpens s before xs middle)
    (second : SecureOpens s middle ys last) : SecureOpens s before (xs ++ ys) last := by
  induction xs generalizing before with
  | nil => exact (show middle = before from first) ▸ second
  | cons x xs ih =>
    obtain ⟨table,proc,limit,v,k,ht,ht',hp,hl,call,ok,low,installed,kept,calls,rest⟩ := first
    exact ⟨table,proc,limit,v,k,ht,ht',hp,hl,call,ok,low,installed,kept,calls,ih rest⟩

namespace OpenPrefix

variable {c : InitLibcCall} {s : InitLibcSyms} {kp last dst : KernelData}
  {i : Nat} {opens : List (KernelState × Decision)} {r sp : KernelState × Decision} {vp v : BitVec 64}

theorem start (c : InitLibcCall) (s : InitLibcSyms) (kp : KernelData) :
    OpenPrefix c s kp 0 [] kp := by
  exact ⟨rfl, by simp, by intro j r; simp, rfl⟩

theorem skip (h : OpenPrefix c s kp i opens last) (valid : ¬ c.Nval kp i) :
    OpenPrefix c s kp (i+1) opens last := by
  refine { h with count := ?_ }
  simpa [List.range_succ, valid] using h.count

private theorem slotAt (h : OpenPrefix c s kp i opens last) (bound : i < 3) (flag : c.Nval kp i) :
    (c.nvalSlots kp)[opens.length]? = some i := by
  change ((List.range 3).filter (fun j => decide (c.Nval kp j)))[opens.length]? = _
  rw [show 3 = (i+1) + (3 - (i+1)) by omega, List.range_add, List.range_succ,
    List.filter_append, List.filter_append]
  simp only [List.filter_cons, decide_eq_true flag, ↓reduceIte, List.filter_nil]
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_eq h.count.symm), h.count,
    Nat.sub_self]
  rfl

private theorem modesAppend (h : OpenPrefix c s kp i opens last) (bound : i < 3)
    (flag : c.Nval kp i)
    (mode : MadeCall r.1 Open.number (fun a => a.arg3 = c.frame + BitVec.ofNat 64 (8*i))) :
    c.OpenModes kp (opens ++ [r]) := by
  intro j q seen
  by_cases earlier : j < opens.length
  · rw [List.getElem?_append_left earlier] at seen
    exact h.modes j q seen
  · have atEnd : j = opens.length := by
      obtain ⟨inRange, _⟩ := List.getElem?_eq_some_iff.mp seen
      simp only [List.length_append,List.length_singleton] at inRange
      omega
    subst j
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at seen
    obtain rfl := Option.some.inj seen
    exact ⟨i,h.slotAt bound flag,mode⟩

theorem accept (h : OpenPrefix c s kp i opens last) (bound : i < 3) (flag : c.Nval kp i)
    (mode : MadeCall r.1 Open.number (fun a => a.arg3 = c.frame + BitVec.ofNat 64 (8*i)))
    (table : last.currentFileTable? = r.1.external.currentFileTable?)
    (files : SecureFilesKept last r.1.external) (calls : ∃ t, CallsKeptApart last r.1.external t id [])
    (ready : SecureOpenAt s r.1.external)
    (call : CallReplied r.1 r.2 Open.number (DevNullOpenArgs s) v dst) (ok : v.msb = false) :
    OpenPrefix c s kp (i+1) (opens ++ [r]) dst := by
  refine ⟨h.history.append ((ready.returned call).secureOpens_cons table files calls call ok
    (show SecureOpens s dst [] dst from rfl)), ?_, h.modesAppend bound flag mode, ?_⟩
  · intro q mem
    rcases List.mem_append.mp mem with earlier | here
    · exact h.ready q earlier
    · exact List.mem_singleton.mp here ▸ ready
  · simp [List.range_succ, flag, h.count]

theorem fail (h : OpenPrefix c s kp i opens last) (bound : i < 3) (flag : c.Nval kp i)
    (mode : MadeCall r.1 Open.number (fun a => a.arg3 = c.frame + BitVec.ofNat 64 (8*i)))
    (poll : CallReplied sp.1 sp.2 Poll.number c.PollArgs vp kp) (ok : (vp.setWidth 32).msb = false)
    (input : c.StdPollInput sp.1.external) (entryFiles : SecureFilesKept c.mem sp.1.external)
    (files : SecureFilesKept last r.1.external)
    (table : r.1.external.currentFileTable? = last.currentFileTable?)
    (calls : ∃ t, CallsKeptApart last r.1.external t id [])
    (call : CallReplied r.1 r.2 Open.number (DevNullOpenArgs s) v dst) (negative : v.msb = true)
    {out : KernelData} (haltFiles : SecureFilesKept dst out) :
    c.SecureCrashed s (sp :: (opens ++ [r])) (some out) := by
  obtain ⟨slot, _⟩ := List.getElem?_eq_some_iff.mp (h.slotAt bound flag)
  have size : (opens ++ [r]).length ≤ c.nvalCount kp := by
    change _ ≤ (c.nvalSlots kp).length
    simp only [List.length_append,List.length_singleton]
    omega
  exact ⟨sp,vp,kp,_,rfl,poll,input,entryFiles,.inr ⟨ok,opens,r,rfl,size,last,h.history,
    files,table,calls,⟨v,dst,call,negative,by simpa using haltFiles⟩,h.modesAppend bound flag mode⟩⟩

theorem done (h : OpenPrefix c s kp 3 opens last)
    (poll : CallReplied sp.1 sp.2 Poll.number c.PollArgs vp kp) (ok : (vp.setWidth 32).msb = false)
    (input : c.StdPollInput sp.1.external) (entryFiles : SecureFilesKept c.mem sp.1.external)
    {out : KernelData} (table : out.currentFileTable? = last.currentFileTable?)
    (files : SecureFilesKept last out) (calls : ∃ t, CallsKeptApart last out t id [(s.tls.libc + 2, 1)]) :
    c.SecureDone s (sp :: opens) (some out) := by
  refine ⟨sp,vp,kp,opens,rfl,poll,ok,h.count,last,h.history,?_,h.modes,input,entryFiles⟩
  intro m hm
  cases hm
  exact ⟨table,files,calls⟩

theorem stdFdsOpen (h : OpenPrefix c s kp 3 opens last) {initial : FileTable}
    (table : kp.currentFileTable? = some initial)
    (enough : missingStdFds initial ≤ c.nvalCount kp) : StdFdsOpen last := by
  exact h.history.stdFdsOpen h.ready table ((show opens.length = c.nvalCount kp from h.count) ▸ enough)

end OpenPrefix

theorem secureCrashed_of_poll {c : InitLibcCall} {s : InitLibcSyms}
    {sp : KernelState × Decision} {vp : BitVec 64} {kp out : KernelData}
    (poll : CallReplied sp.1 sp.2 Poll.number c.PollArgs vp kp) (negative : (vp.setWidth 32).msb = true)
    (input : c.StdPollInput sp.1.external) (entryFiles : SecureFilesKept c.mem sp.1.external)
    (haltFiles : SecureFilesKept kp out) : c.SecureCrashed s [sp] (some out) :=
  ⟨sp,vp,kp,[],rfl,poll,input,entryFiles,.inl ⟨negative,rfl,by simpa using haltFiles⟩⟩
end LinuxUserProofs.Musl.InitLibcCall
