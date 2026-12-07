import LinuxUserProofs.VM.PureCallBound
import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.ErrnoLocation
import LinuxUserProofs.Musl.SyscallRet.Generated
import X86Proofs.VM.EnvAttr

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.Musl.SyscallRet.Generated

def ErrorResult (r : BitVec 64) : Prop := (0xfffffffffffff000 : BitVec 64) < r

instance (r : BitVec 64) : Decidable (ErrorResult r) := inferInstanceAs (Decidable (_ < _))

def SyscallErrorBacking (m : KernelData) (rsp raw slot : BitVec 64) (backing : BackingStore) : Prop :=
  ∃ link : BitVec 64, backing =
    (memStore (memStore (memStore m (rsp - 16) raw) (rsp - 32) link) slot (-raw.setWidth 32)).backing

structure SyscallRetErrorOk (code : CodeMap) (c : CFG.Values Value Reg.count × KernelData) :
    Prop where
  codeLow : ∀ x ∈ code, x.1.toNat < Memory.userLimit
  saved : Writable code c.2 (c.1[4].get 64 - 16) 8 ∧ Readable c.2 (c.1[4].get 64 - 16) 8
  link : Writable code c.2 (c.1[4].get 64 - 32) 8 ∧ Readable c.2 (c.1[4].get 64 - 32) 8
  fs : Readable c.2 (c.1[53].get 64) 8
  slot : Writable code c.2 (errnoSlot c.2 (c.1[53].get 64)) 4
  savedApart : ApartAll c.2 [c.1[53].get 64, c.1[4].get 64] [(c.1[4].get 64 - 16, 8)]
  linkApart : ApartAll c.2 [c.1[53].get 64, c.1[4].get 64 - 16, c.1[4].get 64]
    [(c.1[4].get 64 - 32, 8)]
  slotApart : ApartAll c.2 [c.1[4].get 64] [(errnoSlot c.2 (c.1[53].get 64), 4)]

def syscallRetSpec (code : CodeMap) : FnSpec KernelData where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ Readable m (args[4].get 64) 8 ∧
    (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit ∧
    (ErrorResult (args[7].get 64) → SyscallRetErrorOk code c)
  post c o := o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    (ErrorResult (c.1[7].get 64) → o.values[0] = ⟨64, -1⟩ ∧
      memLoad o.store (errnoSlot c.2 (c.1[53].get 64)) 32 = (-c.1[7].get 64).setWidth 32 ∧
      SyscallErrorBacking c.2 (c.1[4].get 64) (c.1[7].get 64)
        (errnoSlot c.2 (c.1[53].get 64)) o.store.backing ∧
      KeptApart c.2 o.store [(c.1[4].get 64 - 16, 8), (c.1[4].get 64 - 32, 8),
        (errnoSlot c.2 (c.1[53].get 64), 4)]) ∧
    (¬ErrorResult (c.1[7].get 64) → o.values[0] = ⟨64, c.1[7].get 64⟩ ∧ o.store = c.2)

@[vm_env "__syscall_ret"]
def syscallRetEnv : VmEnvironmentFragment KernelData where
  callees := [{ name := "__errno_location", sig := FnSig.abi, spec := fun _ _ => errnoLocationSpec,
                source := ``LinuxUserProofs.Musl.errnoLocation_satisfies }]

def SyscallRetContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, π⟩ →
    Fn.__syscall_ret.code.Placed π img.code →
    syscallRetEnv.Holds img π →
    Satisfies img "__syscall_ret" (syscallRetSpec img.code)

def ErrnoSlotApart (m : KernelData) (fs : BitVec 64) : Prop :=
  Apart m fs 8 (errnoSlot m fs) 4

theorem syscallRet_errno_observed {code : CodeMap} {c : CFG.Values Value Reg.count × KernelData}
    {o : CFG.Output Value KernelData Reg.count} (he : ErrorResult (c.1[7].get 64))
    (ok : SyscallRetErrorOk code c) (apart : ErrnoSlotApart c.2 (c.1[53].get 64))
    (post : (syscallRetSpec code).post c o) :
    errnoSlot o.store (c.1[53].get 64) = errnoSlot c.2 (c.1[53].get 64) ∧
      memLoad o.store (errnoSlot o.store (c.1[53].get 64)) 32 = (-c.1[7].get 64).setWidth 32 := by
  obtain ⟨-, -, -, error, -⟩ := post
  obtain ⟨-, value, _, kept⟩ := error he
  have word : memLoad o.store (c.1[53].get 64) 64 = memLoad c.2 (c.1[53].get 64) 64 := by
    apply kept.load ok.fs
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ok.savedApart _ (by simp) _ (List.mem_singleton_self _)
    · exact ok.linkApart _ (by simp) _ (List.mem_singleton_self _)
    · exact apart
  have slot : errnoSlot o.store (c.1[53].get 64) = errnoSlot c.2 (c.1[53].get 64) :=
    congrArg (· + 0x34) word
  exact ⟨slot, slot ▸ value⟩

section Proof

open Fn.__syscall_ret

private abbrev retAt (b : Nat) (body : Body KernelData) (v : CFG.Values Value Reg.count)
    (m : KernelData) : Thread KernelData :=
  ⟨"__syscall_ret", b, 0, ⟨v, body, m⟩, []⟩

private noncomputable abbrev retMem (π : Placement) (v : CFG.Values Value Reg.count) (m : KernelData) :=
  memStore (memStore m (v[4].get 64 - 16) (v[7].get 64)) (v[4].get 64 - 32) (π.pc code 7)

private theorem retAbove (r : BitVec 64) :
    (!((cmpSpec r 0xfffffffffffff000).CF || (cmpSpec r 0xfffffffffffff000).ZF)) = true ↔
      ErrorResult r := by
  rw [cmpSpec_ZF]
  change (!(decide (r.toNat < _) || (r == _))) = true ↔ _
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  unfold ErrorResult
  bv_omega

private theorem retBranch {img : Image KernelData} {π : Placement}
    (hF : img.func "__syscall_ret" = some (ir π)) (v : CFG.Values Value Reg.count) (m : KernelData) :
    ∃ w, (retAt 0 (b0 π) v m).blockStep img = .next
        (if ErrorResult (v[7].get 64) then retAt 2 (b2 π) w m else retAt 1 (b1 π) w m) ∧
      VM.RegistersPreserved (4 :: 7 :: calleeSaved) v w := by
  by_cases he : ErrorResult (v[7].get 64)
  all_goals
    refine ⟨?w, ?step, ?preserved⟩
    case step =>
      rw [Thread.blockStep_enter hF, b0_eval]
      simp only [retAbove, he, ↓reduceIte, Thread.transfer_jump_local,
        Thread.enter_of_func hF, ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;> rfl
    case preserved =>
      unfold VM.RegistersPreserved calleeSaved
      program_keep <;> subst_vars <;> rfl

private theorem retSuccess {img : Image KernelData} {π : Placement}
    (hF : img.func "__syscall_ret" = some (ir π)) {v w : CFG.Values Value Reg.count} {m : KernelData}
    (keep : VM.RegistersPreserved (4 :: 7 :: calleeSaved) v w)
    (he : ¬ErrorResult (v[7].get 64)) (read : Readable m (v[4].get 64) 8)
    (low : (memLoad m (v[4].get 64) 64).toNat < Memory.userLimit) :
    ∃ o, Thread.Exec img (retAt 1 (b1 π) w m) o ∧ (syscallRetSpec img.code).post (v, m) o := by
  have rsp := keep.get 4 (by decide) (by decide)
  have arg := keep.get 7 (by decide) (by decide)
  have saved : VM.RegistersPreserved calleeSaved v w :=
    keep.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  refine ⟨?_, .done ?step, ?post⟩
  case step =>
    rw [Thread.blockStep_enter hF, b1_eval]
    simp only [rsp, read, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post =>
    refine ⟨rfl, saved.trans ?_, rfl, fun h => (he h).elim, fun _ => ⟨?_, rfl⟩⟩
    · unfold VM.RegistersPreserved calleeSaved
      program_keep <;> subst_vars <;> rfl
    · change (⟨64, w[7].get 64⟩ : Value) = _
      rw [arg]

private theorem retErrorCall {img : Image KernelData} {π : Placement}
    (hF : img.func "__syscall_ret" = some (ir π)) (placed : code.Placed π img.code)
    (hm : Satisfies img "__errno_location" errnoLocationSpec)
    {v w : CFG.Values Value Reg.count} {m : KernelData}
    (preserved : VM.RegistersPreserved (4 :: 7 :: calleeSaved) v w)
    (ok : SyscallRetErrorOk img.code (v, m)) :
    ∃ u, Thread.Reaches img (retAt 2 (b2 π) w m) (retAt 3 (b3 π) u (retMem π v m)) ∧
      u[0].get 64 = errnoSlot m (v[53].get 64) ∧ u[4].get 64 = v[4].get 64 - 24 ∧
      VM.RegistersPreserved calleeSaved v u := by
  have saved : VM.RegistersPreserved calleeSaved v w :=
    preserved.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have sp := congrArg (Value.get 64) (preserved.get 4 (by decide) (by decide))
  have arg := congrArg (Value.get 64) (preserved.get 7 (by decide) (by decide))
  have fs := congrArg (Value.get 64) (saved.get 53 (by decide) (by decide))
  let m₁ := memStore m (v[4].get 64 - 16) (v[7].get 64)
  let link := π.pc code 7
  have wr : Writable img.code m₁ (v[4].get 64 - 32) 8 := ok.link.1.memStore _ _
  have wrSaved : Writable img.code m (v[4].get 64 - 16) 8 := ok.saved.1
  obtain ⟨args, finish, asp, keep⟩ : ∃ args,
      (retAt 2 (b2 π) w m).cursor.finish (dialect img.code) =
        .call ⟨.fn "__errno_location", args, retMem π v m⟩
          {size := 0, target := .local 3, kept := #v[], arity := rfl, guard := some ⟨64, link⟩} ∧
      args[4].get 64 = v[4].get 64 - 32 ∧ VM.RegistersKeptBut [4] w args := by
    refine ⟨?a, ?fin, ?_, ?preserved⟩
    case fin =>
      show (b2 π).eval (dialect img.code) w m = _
      rw [b2_eval]
      dsimp only [m₁] at wr
      simp only [sp, arg, wrSaved, wr, ↓reduceIte]
      rfl
    case preserved => program_kept_but
    exact Value.get_mk64 _
  have afs : args[53].get 64 = v[53].get 64 := by rw [keep.get 53 (by decide) (by decide), fs]
  have hload : memLoad (retMem π v m) (v[4].get 64 - 32) 64 = link :=
    memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ wr
  have low : link.toNat < Memory.userLimit := by
    have := ok.codeLow _ (placed.instr_bytes (j := 7) (bytes := [0x48]) rfl _
      (mem_codeRange _ [0x48] 0 (by simp)))
    simpa [link] using this
  have pre : errnoLocationSpec.pre (args, retMem π v m) args (retMem π v m) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · rw [afs]; exact (ok.fs.memStore _ _).memStore _ _
    · rw [asp]; exact (ok.link.2.memStore _ _).memStore _ _
    · rw [asp, hload]; exact low
  obtain ⟨o, ⟨o0, o4, okept, tag, store⟩, reach⟩ :=
    hm.call (t := retAt 2 (b2 π) w m) hF rfl finish pre
  have accepted : Frame.accepts (some ⟨64, link⟩) o.tag = true := by
    rw [tag]
    change Frame.accepts _ (some ⟨64, memLoad (retMem π v m) (args[4].get 64) 64⟩) = true
    rw [asp, hload]
    simp
  have enter : Thread.enter img "__syscall_ret" 3 o.values o.store [] =
      some (retAt 3 (b3 π) o.values o.store) := by
    simp [Thread.enter_of_func hF, ir, Table.reduceGet?]
  have r := reach _ accepted enter
  change o.store = retMem π v m at store
  rw [store] at r
  have loads := (KeptApart.store m (v[4].get 64 - 16) (v[7].get 64)).trans
    (KeptApart.store m₁ (v[4].get 64 - 32) link)
  have ld : memLoad (retMem π v m) (v[53].get 64) 64 = memLoad m (v[53].get 64) 64 := by
    apply loads.load ok.fs
    intro range member
    rcases List.mem_append.mp member with first | second
    · exact ok.savedApart _ (by simp) _ first
    · exact ok.linkApart _ (by simp) _ second
  refine ⟨o.values, r, ?_, ?_, saved.trans ((keep.preserved (by decide +kernel)).trans
    (okept.preserved (by decide +kernel)))⟩
  · change o.values[0] = ⟨64, errnoSlot (retMem π v m) (args[53].get 64)⟩ at o0
    rw [o0, Value.get_mk64, afs]
    exact congrArg (· + 0x34) ld
  · change o.values[4] = ⟨64, args[4].get 64 + 8⟩ at o4
    rw [o4, Value.get_mk64, asp]
    bv_omega

private theorem retErrorReturn {img : Image KernelData} {π : Placement}
    (hF : img.func "__syscall_ret" = some (ir π)) {v u : CFG.Values Value Reg.count} {m : KernelData}
    (he : ErrorResult (v[7].get 64)) (hok : SyscallRetErrorOk img.code (v, m))
    (hread : Readable m (v[4].get 64) 8)
    (hlow : (memLoad m (v[4].get 64) 64).toNat < Memory.userLimit)
    (hslot : u[0].get 64 = errnoSlot m (v[53].get 64))
    (hsp : u[4].get 64 = v[4].get 64 - 24) (hp : VM.RegistersPreserved calleeSaved v u) :
    ∃ o, Thread.Exec img (retAt 3 (b3 π) u (retMem π v m)) o ∧ (syscallRetSpec img.code).post (v, m) o := by
  let sp := v[4].get 64
  let r := v[7].get 64
  let slot := errnoSlot m (v[53].get 64)
  let saved := memStore m (sp - 16) r
  let linked := retMem π v m
  let err := -r.setWidth 32
  let outMem := memStore linked slot err
  have k₁ : KeptApart m saved [(sp - 16, 8)] := KeptApart.store _ _ _
  have k₂ : KeptApart saved linked [(sp - 32, 8)] := KeptApart.store _ _ _
  have kstack := k₁.trans k₂
  have k₃ : KeptApart linked outMem [(slot, 4)] :=
    ⟨memStore_kernel_eq _ _ _, fun a low apart =>
      memLoad_memStore_apart_kernel linked err low (apart _ (List.mem_singleton_self _))⟩
  have kept : KeptApart m outMem [(sp - 16, 8), (sp - 32, 8), (slot, 4)] := kstack.trans k₃
  have savedRead : Readable linked (sp - 16) 8 := kstack.readable hok.saved.2
  have slotWrite : Writable img.code linked slot 4 := kstack.writable hok.slot
  have retRead : Readable outMem sp 8 := kept.readable hread
  have savedValue : memLoad linked (sp - 16) 64 = r :=
    (k₂.load (k₁.readable hok.saved.2) (fun w hw =>
      k₁.apart (hok.linkApart _ (by simp) w hw))).trans
      (memLoad_memStore_kernel img.code m _ (by decide) (by decide) r hok.saved.1)
  have retValue : memLoad outMem sp 64 = memLoad m sp 64 := by
    apply kept.load hread
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hok.savedApart _ (by simp) _ (List.mem_singleton_self _)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hok.linkApart _ (by simp) _ (List.mem_singleton_self _)
    exact hok.slotApart _ (List.mem_singleton_self _) _ hw
  have p8 : u[4].get 64 + 8 = sp - 16 := by rw [hsp]; dsimp only [sp]; bv_omega
  have p24 : u[4].get 64 + 24 = sp := by rw [hsp]; exact BitVec.sub_add_cancel ..
  have p32 : u[4].get 64 + 32 = sp + 8 := by rw [hsp]; dsimp only [sp]; bv_omega
  change (memLoad m sp 64).toNat < Memory.userLimit at hlow
  change u[0].get 64 = slot at hslot
  dsimp only [linked] at savedRead savedValue slotWrite
  dsimp only [outMem, linked, err] at retRead retValue
  refine ⟨?o, .done ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter hF, b3_eval]
    simp only [p8, p24, p32, hslot, savedRead, savedValue, slotWrite, retRead, retValue, hlow,
      true_and, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  refine ⟨rfl, hp.trans ?_, rfl, fun _ => ⟨rfl, ?_, ⟨π.pc code 7, rfl⟩, kept⟩, fun h => (h he).elim⟩
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact (memLoad_memStore_kernel img.code linked slot (by decide) (by decide) err slotWrite).trans
      (BitVec.setWidth_neg_of_le (by decide : 32 ≤ 64)).symm

@[vm_spec "__syscall_ret"]
theorem syscallRet_satisfies (img : Image KernelData) (π : Placement)
    (h : img.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, π⟩)
    (placed : Fn.__syscall_ret.code.Placed π img.code) (env : syscallRetEnv.Holds img π) :
    Satisfies img "__syscall_ret" (syscallRetSpec img.code) := by
  rintro ⟨_, _⟩ v m ⟨rfl, rfl, read, low, errorOk⟩
  have hf : img.func "__syscall_ret" = some (ir π) := Image.func_of_entry h
  have entry := (Thread.enterFn_of_func hf v m []).trans (Thread.enter_of_blocks (b := 0) hf rfl v m [])
  obtain ⟨w, branch, keep⟩ := retBranch hf v m
  by_cases he : ErrorResult (v[7].get 64)
  · rw [ite_eq_left he] at branch
    obtain ⟨u, call, slot, sp, kept⟩ := retErrorCall hf placed env.1 keep (errorOk he)
    obtain ⟨o, finish, post⟩ := retErrorReturn hf he (errorOk he) read low slot sp kept
    exact ⟨_, o, entry, .next branch (call.exec finish), post⟩
  · rw [ite_eq_right he] at branch
    obtain ⟨o, finish, post⟩ := retSuccess hf keep he read low
    exact ⟨_, o, entry, .next branch finish, post⟩

theorem syscallRet_satisfies_linked (img : Image KernelData) (π : Placement)
    (h : img.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, π⟩)
    (placed : Fn.__syscall_ret.code.Placed π img.code)
    (_linked : syscallRetEnv.Linked π img.code) (env : syscallRetEnv.Holds img π) :
    Satisfies img "__syscall_ret" (syscallRetSpec img.code) :=
  syscallRet_satisfies img π h placed env

end Proof

open LinuxUserProofs.VM in
open SyscallRet.Generated.Fn.__syscall_ret in

theorem syscallRet_bounded (img : Image KernelData) (π ε : Placement)
    (hr : img.entry "__syscall_ret" = some ⟨fn, π⟩)
    (he : img.entry "__errno_location" = some ⟨ErrnoLocation.Generated.Fn.__errno_location.fn, ε⟩) :
    PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => 14) := by
  have hf : img.func "__syscall_ret" = some (ir π) := Image.func_of_entry hr
  have hε : img.func "__errno_location" = some (ErrnoLocation.Generated.Fn.__errno_location.ir ε) :=
    Image.func_of_entry he
  have last {args m t} (entry : Thread.enter img "__syscall_ret" 3 args m [] = some t) :
      PrefixBound img t 6 := by
    apply prefixBound_at (tail := 0) hf (body := b3 π) rfl entry
    intro v step
    rw [b3_eval] at step
    dsimp only at step
    repeat' split at step
    all_goals contradiction
  have errno {args m guard t} (entry : Thread.enterFn img "__errno_location" args m
      [.call "__syscall_ret" 3 guard] = some t) : PrefixBound img t 9 := by
    rw [Thread.enterFn_of_func hε] at entry
    apply prefixBound_at (tail := 6) hε (body := ErrnoLocation.Generated.Fn.__errno_location.b0 ε) rfl entry
    intro v step
    rw [ErrnoLocation.Generated.Fn.__errno_location.b0_eval] at step
    repeat' split at step <;> try contradiction
    rw [Thread.transfer_returned, Thread.ret_call] at step
    split at step
    · exact last (Thread.Outcome.ofOption_eq_next.mp step)
    · contradiction
  have callErrno {args m t} (entry : Thread.enter img "__syscall_ret" 2 args m [] = some t) :
      PrefixBound img t 12 := by
    apply prefixBound_at (tail := 9) hf (body := b2 π) rfl entry
    intro v step
    rw [b2_eval] at step
    dsimp only at step
    repeat' split at step <;> try contradiction
    exact errno (Thread.Outcome.ofOption_eq_next.mp step)
  intro _ args m _ t entry
  rw [Thread.enterFn_of_func hf] at entry
  apply prefixBound_at (tail := 12) hf (body := b0 π) rfl entry
  intro v step
  rw [b0_eval] at step
  split at step
  · exact callErrno (Thread.Outcome.ofOption_eq_next.mp step)
  · apply prefixBound_at (tail := 10) hf (body := b1 π) rfl (Thread.Outcome.ofOption_eq_next.mp step)
    intro w step
    rw [b1_eval] at step
    split at step <;> contradiction

example : Fn.__syscall_ret.code.relocs.map (·.sym) = ["__errno_location"] := by decide

theorem errorResult_result (e : Syscalls.Errno) : ErrorResult e.result := by
  obtain ⟨v, h0, h1⟩ := e
  unfold ErrorResult Syscalls.Errno.result
  rw [BitVec.lt_def, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
  have h : (-(v : Int)) = ((18446744073709551616 - v : Nat) : Int) + (-1) * 18446744073709551616 := by
    omega
  have h2 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [h, h2, Int.add_mul_emod_self_right]
  have h3 : (0xfffffffffffff000 : BitVec 64).toNat = 18446744073709547520 := rfl
  rw [h3, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  omega

example : ¬ErrorResult 0 ∧ ¬ErrorResult 5 ∧ ¬ErrorResult (-4096) ∧ ErrorResult (-1) ∧
    ErrorResult (-4095) := by decide

theorem syscall_ret_errno_ebadf (code : CodeMap)
    (c : CFG.Values Value Reg.count × KernelData)
    (o : CFG.Output Value KernelData Reg.count) (hr : c.1[7].get 64 = -9)
    (h0 : o.values[0] = ⟨64, -1⟩) (h4 : o.values[4] = ⟨64, c.1[4].get 64 + 8⟩)
    (hsaved : VM.RegistersPreserved calleeSaved c.1 o.values)
    (htag : o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩)
    (herrno : memLoad o.store (errnoSlot c.2 (c.1[53].get 64)) 32 = 9)
    (backing : SyscallErrorBacking c.2 (c.1[4].get 64) (c.1[7].get 64)
      (errnoSlot c.2 (c.1[53].get 64)) o.store.backing)
    (hkept : KeptApart c.2 o.store [(c.1[4].get 64 - 16, 8), (c.1[4].get 64 - 32, 8),
      (errnoSlot c.2 (c.1[53].get 64), 4)]) :
    (syscallRetSpec code).post c o :=
  ⟨h4, hsaved, htag, fun _ => ⟨h0, by rw [herrno, hr]; decide, backing, hkept⟩,
    fun h => absurd (by rw [hr]; decide) h⟩

theorem syscall_ret_errno_result (code : CodeMap)
    (c : CFG.Values Value Reg.count × KernelData)
    (o : CFG.Output Value KernelData Reg.count) (hr : c.1[7].get 64 = 5)
    (h0 : o.values[0] = ⟨64, 5⟩) (h4 : o.values[4] = ⟨64, c.1[4].get 64 + 8⟩)
    (hsaved : VM.RegistersPreserved calleeSaved c.1 o.values)
    (htag : o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩) (hstore : o.store = c.2) :
    (syscallRetSpec code).post c o :=
  ⟨h4, hsaved, htag, fun h => absurd h (by rw [hr]; decide), fun _ => ⟨by rw [h0, hr], hstore⟩⟩

theorem syscall_ret_rejects_unset_errno (code : CodeMap)
    (c : CFG.Values Value Reg.count × KernelData)
    (o : CFG.Output Value KernelData Reg.count) (hr : c.1[7].get 64 = -9)
    (herrno : memLoad o.store (errnoSlot c.2 (c.1[53].get 64)) 32 = 0) :
    ¬(syscallRetSpec code).post c o := by
  rintro ⟨-, -, -, herr, -⟩
  have := (herr (by rw [hr]; decide)).2.1
  rw [herrno, hr] at this
  exact absurd this (by decide)

theorem syscall_ret_rejects_minus_one (code : CodeMap)
    (c : CFG.Values Value Reg.count × KernelData)
    (o : CFG.Output Value KernelData Reg.count) (hr : c.1[7].get 64 = 5)
    (h0 : o.values[0] = ⟨64, -1⟩) :
    ¬(syscallRetSpec code).post c o := by
  rintro ⟨-, -, -, -, hok⟩
  have := (hok (by rw [hr]; decide)).1
  rw [h0, hr] at this
  exact absurd this (by decide)

namespace SyscallRet.Sanity

private def retPlace : Placement := ⟨0x2000, fun _ => 0x2080⟩
private def errnoPlace : Placement := ⟨0x2080, fun _ => 0⟩
private def code : CodeMap :=
  codeRange retPlace.base (SyscallRet.Generated.Fn.__syscall_ret.code.fill retPlace) ++
  codeRange errnoPlace.base (ErrnoLocation.Generated.Fn.__errno_location.code.fill errnoPlace)
private noncomputable def img : Image KernelData := Image.ofList
  [⟨SyscallRet.Generated.Fn.__syscall_ret.fn, retPlace⟩,
   ⟨ErrnoLocation.Generated.Fn.__errno_location.fn, errnoPlace⟩] code

private theorem retPlaced : SyscallRet.Generated.Fn.__syscall_ret.code.Placed retPlace code := by
  refine ⟨fun _ hx => List.mem_append_left _ hx, ?_, ?_⟩
  · intro rl hr
    simp only [SyscallRet.Generated.Fn.__syscall_ret.code, List.mem_singleton] at hr
    subst rl
    decide
  · simp [SyscallRet.Generated.Fn.__syscall_ret.code]

private theorem retHolds :
    Satisfies img "__syscall_ret" (syscallRetSpec code) := by
  apply syscallRet_satisfies_linked img retPlace rfl retPlaced
  · exact ⟨by decide, trivial, trivial⟩
  · exact ⟨errnoLocation_satisfies img errnoPlace rfl, trivial⟩

private def mem : KernelData :=
  let rw : AddressSpace.Permissions := {read := true, write := true}
  let rx : AddressSpace.Permissions := {read := true, execute := true}
  let space : AddressSpace := {
    regions := ((∅ : Std.TreeMap Nat AddressSpace.Region).insert 2
      {pageCount := 1, permissions := rx}).insert 16 {pageCount := 1, permissions := rw}
    pages := ((∅ : Std.TreeMap Nat AddressSpace.Page).insert 2
      {backing := some 1}).insert 16 {backing := some 0} }
  let text := code.foldl (fun p x =>
    p.set ⟨x.1.toNat % 4096, Nat.mod_lt _ (by decide)⟩ x.2) BackingStore.PageBytes.zeros
  let data := (BackingStore.PageBytes.zeros.set ⟨2, by decide⟩ 1).set ⟨257, by decide⟩ 0x20
  {current := some ⟨2⟩
   tasks := (∅ : Std.TreeMap Tid Task compare).insert ⟨2⟩ {process := ⟨2⟩, phase := .user}
   spaces := (∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩ space
   backing := {nextPage := 2, pages := ((∅ : Std.TreeMap Nat BackingStore.PageBytes).insert
     0 data).insert 1 text}}

private def args (r : BitVec 64) : Values Value Reg.count := Vector.ofFn fun i =>
  ⟨64, match i.val with | 4 => 0x10100 | 7 => r | 53 => 0x10000 | _ => 0⟩

private def inPage (a : BitVec 64) (n : Nat) : Prop :=
  65536 ≤ a.toNat ∧ a.toNat + n ≤ 69632

private theorem mapped {x : Nat} (lo : 65536 ≤ x) (hi : x < 69632) :
    (Memory.space mem).mappingAt? x = some {backing := some 0, permissions := {read := true, write := true}} := by
  change (Memory.space mem).mapping? (x / 4096) = _
  rw [show x / 4096 = 16 by omega]
  decide +kernel

private theorem readable {a : BitVec 64} {n : Nat} (h : inPage a n) : Readable mem a n := by
  obtain ⟨lo, hi⟩ := h
  exact ⟨by change _ ≤ 2^47; omega, fun i h => ⟨_, mapped (by omega) (by omega), rfl⟩⟩

private theorem codeLoc : code.all (fun x => (Memory.location (Memory.space mem) x.1.toNat).map
    Prod.fst == some 1) = true := by decide +kernel

private theorem addr_add {a : BitVec 64} {i n : Nat} (hi : i < n) (h : inPage a n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  obtain ⟨_, hb⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem loc {x : Nat} (lo : 65536 ≤ x) (hi : x < 69632) :
    Memory.location (Memory.space mem) x = some (0, x % 4096) :=
  Memory.location_of_mapping _ _ _ _ (mapped lo hi) rfl

private theorem writable {a : BitVec 64} {n : Nat} (h : inPage a n) :
    Writable code mem a n := by
  obtain ⟨lo, hi⟩ := h
  refine ⟨(readable ⟨lo, hi⟩).1, fun i hl => ⟨_, mapped (by omega) (by omega), rfl⟩, ?_⟩
  intro x hx i hi' j hj cell left right
  obtain rfl : i = 0 := by omega
  have left' : Memory.location (Memory.space mem) x.1.toNat = some cell := by simpa using left
  have p := List.all_eq_true.mp codeLoc x hx
  rw [addr_add hj ⟨lo, hi⟩, loc (by omega) (by omega)] at right
  rw [left', ← Option.some.inj right] at p
  contradiction

private theorem apart {a b : BitVec 64} {n m : Nat}
    (ha : inPage a n) (hb : inPage b m) (disjoint : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) :
    Apart mem a n b m := by
  intro i hi j hj cell left right
  have ⟨alo, ahi⟩ := ha
  have ⟨blo, bhi⟩ := hb
  rw [addr_add hi ha, loc (by omega) (by omega)] at left
  rw [addr_add hj hb, loc (by omega) (by omega), ← left] at right
  have off := congrArg Prod.snd (Option.some.inj right)
  change (b.toNat + j) % 4096 = (a.toNat + i) % 4096 at off
  omega

private theorem returnWord : memLoad mem 0x10100 64 = 0x2000 := by kernel_rfl
private theorem errnoAddr : errnoSlot mem 0x10000 = 0x10034 := by kernel_rfl

private theorem argRsp (r : BitVec 64) : (args r)[4].get 64 = 0x10100 := by rw [args, Vector.getElem_ofFn]; rfl
private theorem argFs (r : BitVec 64) : (args r)[53].get 64 = 0x10000 := by rw [args, Vector.getElem_ofFn]; rfl

private theorem errorOk (r : BitVec 64) : SyscallRetErrorOk code (args r, mem) := by
  have low : code.all (fun x => decide (x.1.toNat < Memory.userLimit)) = true := by decide +kernel
  constructor <;> try simp only [argRsp, argFs, errnoAddr]
  · exact fun x h => of_decide_eq_true (List.all_eq_true.mp low x h)
  · exact ⟨writable (by constructor <;> decide), readable (by constructor <;> decide)⟩
  · exact ⟨writable (by constructor <;> decide), readable (by constructor <;> decide)⟩
  · exact readable (by constructor <;> decide)
  · exact writable (by constructor <;> decide)
  all_goals
    simp only [ApartAll, List.mem_cons, List.not_mem_nil, or_false]
    intro a h w hw
    subst w
    repeat' rcases h with h | h
    all_goals exact apart (by constructor <;> decide) (by constructor <;> decide) (by decide)

private theorem run (r : BitVec 64) :
    ∃ t o, Thread.enterFn img "__syscall_ret" (args r) mem [] = some t ∧ Thread.Exec img t o ∧
      (syscallRetSpec code).post (args r, mem) o := by
  apply retHolds
  refine ⟨rfl, rfl, ?_, ?_, fun _ => errorOk r⟩
  · rw [argRsp]
    exact readable (by constructor <;> decide)
  · rw [argRsp, returnWord]
    decide

theorem return_five :
    ∃ t o, Thread.enterFn img "__syscall_ret" (args 5) mem [] = some t ∧ Thread.Exec img t o ∧
      o.values[0] = ⟨64, 5⟩ ∧ o.tag = some ⟨64, 0x2000⟩ ∧ o.store = mem ∧
      memLoad o.store 0x10034 32 = 0 := by
  obtain ⟨t, o, he, ex, _, _, tag, _, success⟩ := run 5
  obtain ⟨rax, store⟩ := success (by decide +kernel)
  exact ⟨t, o, he, ex, rax, tag.trans (congrArg (fun a => some (Value.mk 64 a)) returnWord),
    store, by rw [store]; kernel_rfl⟩

theorem return_ebadf :
    ∃ t o, Thread.enterFn img "__syscall_ret" (args (-9)) mem [] = some t ∧ Thread.Exec img t o ∧
      o.values[0] = ⟨64, -1⟩ ∧ o.tag = some ⟨64, 0x2000⟩ ∧
      memLoad o.store 0x10034 32 = 9 := by
  obtain ⟨t, o, he, ex, _, _, tag, error, _⟩ := run (-9)
  obtain ⟨rax, cell, _⟩ := error (by decide +kernel)
  change memLoad o.store (errnoSlot mem 0x10000) 32 = 9 at cell
  rw [errnoAddr] at cell
  exact ⟨t, o, he, ex, rax, tag.trans (congrArg (fun a => some (Value.mk 64 a)) returnWord), cell⟩

theorem errno_apart : ErrnoSlotApart mem 0x10000 := by
  unfold ErrnoSlotApart
  rw [errnoAddr]
  exact apart (by constructor <;> decide) (by constructor <;> decide) (by decide)

theorem return_ebadf_observed :
    ∃ t o, Thread.enterFn img "__syscall_ret" (args (-9)) mem [] = some t ∧ Thread.Exec img t o ∧
      o.values[0] = ⟨64, -1⟩ ∧ o.values[4] = ⟨64, 0x10100 + 8⟩ ∧
      VM.RegistersPreserved calleeSaved (args (-9)) o.values ∧ o.tag = some ⟨64, 0x2000⟩ ∧
      KeptApart mem o.store [(0x10100 - 16, 8), (0x10100 - 32, 8), (0x10034, 4)] ∧
      errnoSlot o.store 0x10000 = 0x10034 ∧ memLoad o.store (errnoSlot o.store 0x10000) 32 = 9 := by
  obtain ⟨t, o, he, ex, post⟩ := run (-9)
  have err : ErrorResult ((args (-9))[7].get 64) := by decide +kernel
  have fsApart : ErrnoSlotApart (args (-9), mem).2 ((args (-9), mem).1[53].get 64) := by
    change ErrnoSlotApart mem ((args (-9))[53].get 64)
    rw [argFs]; exact errno_apart
  obtain ⟨slot, cell⟩ := syscallRet_errno_observed err (errorOk (-9)) fsApart post
  obtain ⟨sp, saved, tag, error, _⟩ := post
  obtain ⟨rax, _, _, kept⟩ := error err
  change errnoSlot o.store ((args (-9))[53].get 64) = errnoSlot mem ((args (-9))[53].get 64) at slot
  change memLoad o.store (errnoSlot o.store ((args (-9))[53].get 64)) 32 =
    (-(args (-9))[7].get 64).setWidth 32 at cell
  change KeptApart mem o.store [((args (-9))[4].get 64 - 16, 8), ((args (-9))[4].get 64 - 32, 8),
    (errnoSlot mem ((args (-9))[53].get 64), 4)] at kept
  change o.values[4] = ⟨64, (args (-9))[4].get 64 + 8⟩ at sp
  rw [argFs, errnoAddr] at slot kept
  rw [argFs] at cell
  rw [argRsp] at sp kept
  refine ⟨t, o, he, ex, rax, sp, saved, tag.trans (congrArg (fun a => some (Value.mk 64 a))
    returnWord), kept, slot, ?_⟩
  rw [cell]
  decide +kernel

theorem return_five_observed :
    ∃ t o, Thread.enterFn img "__syscall_ret" (args 5) mem [] = some t ∧ Thread.Exec img t o ∧
      o.values[0] = ⟨64, 5⟩ ∧ o.values[4] = ⟨64, 0x10100 + 8⟩ ∧
      VM.RegistersPreserved calleeSaved (args 5) o.values ∧ o.tag = some ⟨64, 0x2000⟩ ∧
      o.store = mem := by
  obtain ⟨t, o, he, ex, sp, saved, tag, _, success⟩ := run 5
  obtain ⟨rax, store⟩ := success (by decide +kernel)
  change o.values[4] = ⟨64, (args 5)[4].get 64 + 8⟩ at sp
  rw [argRsp] at sp
  exact ⟨t, o, he, ex, rax, sp, saved,
    tag.trans (congrArg (fun a => some (Value.mk 64 a)) returnWord), store⟩

private def aliasMem : KernelData :=
  let data := ((BackingStore.PageBytes.zeros.set ⟨2, by decide⟩ 1).set ⟨257, by decide⟩ 0x20).set
    ⟨0x36, by decide⟩ 1
  { mem with backing := { mem.backing with pages := mem.backing.pages.insert 0 data } }

private theorem aliasSlot : errnoSlot aliasMem 0x10034 = 0x10034 := by kernel_rfl

theorem alias_rejected : ¬ErrnoSlotApart aliasMem 0x10034 := by
  intro h
  unfold ErrnoSlotApart at h
  rw [aliasSlot] at h
  have addr : ((0x10034 : BitVec 64) + BitVec.ofNat 64 0).toNat = 65588 := by decide
  have l : Memory.location (Memory.space aliasMem) 65588 = some (0, 52) := by decide +kernel
  have l' : Memory.location (Memory.space aliasMem)
      ((0x10034 : BitVec 64) + BitVec.ofNat 64 0).toNat = some (0, 52) := by rw [addr]; exact l
  exact h 0 (by decide) 0 (by decide) _ l' l'

theorem alias_moves : errnoSlot (memStore aliasMem 0x10034 (9 : BitVec 32)) 0x10034 = 0x3d := by
  kernel_rfl

private def highRetPlace : Placement := ⟨0x100002000, fun _ => 0x100002080⟩
private def highErrnoPlace : Placement := ⟨0x100002080, fun _ => 0⟩
private def highCode : CodeMap :=
  codeRange highRetPlace.base (SyscallRet.Generated.Fn.__syscall_ret.code.fill highRetPlace) ++
  codeRange highErrnoPlace.base
    (ErrnoLocation.Generated.Fn.__errno_location.code.fill highErrnoPlace)
private noncomputable def highImg : Image KernelData := Image.ofList
  [⟨SyscallRet.Generated.Fn.__syscall_ret.fn, highRetPlace⟩,
   ⟨ErrnoLocation.Generated.Fn.__errno_location.fn, highErrnoPlace⟩] highCode

theorem high_placed : SyscallRet.Generated.Fn.__syscall_ret.code.Placed highRetPlace highCode := by
  refine ⟨fun _ hx => List.mem_append_left _ hx, ?_, ?_⟩
  · intro rl hr
    simp only [SyscallRet.Generated.Fn.__syscall_ret.code, List.mem_singleton] at hr
    subst rl
    decide
  · simp [SyscallRet.Generated.Fn.__syscall_ret.code]

theorem high_unlinked : ¬syscallRetEnv.Linked highRetPlace highCode := by
  rintro ⟨below, -⟩
  simp only [VmEnvironmentFragment.CalleesBelow, syscallRetEnv, List.map, AllOf] at below
  exact absurd below.1 (by decide)

theorem high_holds : Satisfies highImg "__syscall_ret" (syscallRetSpec highCode) :=
  syscallRet_satisfies highImg highRetPlace rfl high_placed
    ⟨errnoLocation_satisfies highImg highErrnoPlace rfl, trivial⟩

end SyscallRet.Sanity

end LinuxUserProofs.Musl
