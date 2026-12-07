import LinuxUserProofs.VM.CallCompose
import LinuxUserProofs.VM.ExitCallTimers
import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.SetThreadArea
import LinuxUserProofs.Musl.UnderscoreExit.Generated

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM
open LinuxUserProofs.Musl.UnderscoreExit.Generated

def underscoreExitStatus (args : CFG.Values Value Reg.count) : Nat :=
  ((args[7].get 32).setWidth 8).toNat

def underscoreExitSpec (img : Image KernelData) : VM.CallsSpec where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ ∃ t, m.current = some t ∧ ExitReady m t
  post _ _ _ := False
  exit c tid u rs := rs = [] ∧ ExpiryLocal img.code u.cursor.body ∧
    ExitThread img tid (fun k st => st = underscoreExitStatus c.1 ∧ CallsKeptApart c.2 k tid id [])
      u

def UnderscoreExitContract : Prop :=
  ∀ (img : Image KernelData) (π : Placement),
    img.entry "_Exit" = some ⟨Fn._Exit.fn, π⟩ →
    SatisfiesCalls img "_Exit" (underscoreExitSpec img)

private theorem exitStatus_signExtend (ec : BitVec 32) :
    ((((ec.signExtend 64).setWidth 32).setWidth 8).toNat) = (ec.setWidth 8).toNat := by
  congr 1
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have h32 : i < 32 := by omega
  have h64 : i < 64 := by omega
  simp [h32, h64]

namespace UnderscoreExit

private abbrev atBlock (label : Nat) (body : Body KernelData)
    (v : Values Value Reg.count) (m : KernelData) (s : List (Frame KernelData)) :
    Thread KernelData := ⟨"_Exit", label, 0, ⟨v, body, m⟩, s⟩

variable {img : Image KernelData} {π : Placement}
  (entry : img.entry "_Exit" = some ⟨Fn._Exit.fn, π⟩)

include entry in
private theorem setup (v : Values Value Reg.count) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, StepsN img 2 (atBlock 0 (Fn._Exit.b0 π) v m s) (atBlock 1 (Fn._Exit.b1 π) w m s) ∧
      callNumber w = Syscalls.ExitGroup.number ∧ exitStatus w = underscoreExitStatus v := by
  have hf := Image.func_of_entry entry
  refine ⟨?_, StepsN.of_blockStep (t := atBlock 0 (Fn._Exit.b0 π) v m s)
    (F := Fn._Exit.ir π) hf ?move, ?_, ?_⟩
  case move =>
    rw [Thread.blockStep_enter hf, Fn._Exit.b0_eval, Thread.transfer_jump_local,
      Thread.enter_of_blocks hf (body := Fn._Exit.b1 π) rfl]
    rfl
  · change ((231 : BitVec 64) &&& 0xffffffff) = 231
    decide +kernel
  · change (((((v[7].get 64).setWidth 32).signExtend 64).setWidth 32).setWidth 8).toNat =
      ((v[7].get 32).setWidth 8).toNat
    have low : (v[7].get 64).setWidth 32 = v[7].get 32 :=
      BitVec.setWidth_setWidth_of_le v[7].bits (by decide)
    rw [exitStatus_signExtend, low]

include entry in
private theorem site : SysCall img "_Exit" (Fn._Exit.ir π) 1 2 := by
  refine ⟨Image.func_of_entry entry, ⟨rfl, _, rfl, rfl⟩, _, Image.blockAddr_of_entry entry 1, ?_⟩
  rw [Image.blockAddr_of_entry entry 2]
  change some (π.base + 10) = some ((π.base + 8) + 2)
  rw [BitVec.add_assoc]
  rfl

private theorem kept_of_expiries {start k : KernelData} {tid : Tid} {task : Task}
    (found : start.task? tid = some task) (expired : VM.TimersExpired start k) :
    CallsKeptApart start k tid id [] := by
  refine ⟨⟨task, task.phase, k, found, ?_, rfl⟩, fun a _ apart => ?_⟩
  · change VM.TimersExpired (start.setTask tid task) k
    rwa [setTask_of_found found]
  · clear found apart
    induction expired with
    | refl => rfl
    | expire tm _ _ _ _ ih => exact ih

include entry in
private theorem endpoint {v w : Values Value Reg.count} {m : KernelData} {s : List (Frame KernelData)}
    {tid : Tid} {K : Knows} {L : Lifting img K} {α : Type} {obs : KernelState → Decision → List α}
    {acc : List α} (ready : ExitReady m tid) (num : callNumber w = Syscalls.ExitGroup.number)
    (status : exitStatus w = underscoreExitStatus v) :
    CallsSegment L tid obs (CallsEnd img (underscoreExitSpec img) (v, m) s tid obs acc) 0 acc
      (atBlock 1 (Fn._Exit.b1 π) w m s) := by
  let I := fun (_ : Nat) a u => a = acc ∧ ∃ k, VM.TimersExpired m k ∧ ExitReady k tid ∧
    u = atBlock 1 (Fn._Exit.b1 π) w k s
  refine ⟨I, ?_, ?_, rfl, m, .refl _, ready, rfl⟩
  · rintro _ _ _ ⟨rfl, k, expired, hk, rfl⟩
    obtain ⟨task, _, alone, _⟩ := ready.alone
    have he : ExitThread img tid (fun base st =>
        st = underscoreExitStatus v ∧ CallsKeptApart m base tid id [])
        (atBlock 1 (Fn._Exit.b1 π) w k s) := by
      have live : Live (Fn._Exit.live 1) 7 := by decide +kernel
      refine ⟨?_, k, "_Exit", Fn._Exit.ir π, 1, 2, s, ?step, site entry, live,
        ?nr, hk, ?st, kept_of_expiries alone.found expired⟩
      case step =>
        rw [Thread.step_last (t := atBlock 1 (Fn._Exit.b1 π) w k s) (Image.func_of_entry entry)
          (by change ¬ 1 < 1; decide)]
        change Thread.transfer img _ _ _ ((Fn._Exit.b1 π).eval _ w k) = _
        rw [Fn._Exit.b1_eval]
        rfl
      case nr => exact num
      case st => exact status
    exact .inl (.inr ⟨.inl (he.imp fun _ _ _ => trivial), [], ⟨rfl, trivial, he⟩,
      (List.append_nil _).symm⟩)
  · rintro _ _ _ _ file opened state dl tm ⟨ha, k, expired, hk, rfl⟩ hf ht hs
    exact ⟨ha, _, expired.appendExpiry tm hf ht hs, hk.expired, rfl⟩

end UnderscoreExit

@[vm_spec "_Exit"]
theorem underscoreExit_satisfies (img : Image KernelData) (π : Placement)
    (entry : img.entry "_Exit" = some ⟨Fn._Exit.fn, π⟩) :
    SatisfiesCalls img "_Exit" (underscoreExitSpec img) := by
  intro _
  refine ⟨2, ?_⟩
  rintro ⟨v, m⟩ args mem _ ⟨ha, hm, t, ht, ready⟩ s
  change args = v at ha
  change mem = m at hm
  subst args mem
  have hf := Image.func_of_entry entry
  have entered : Thread.enterFn img "_Exit" v m s =
      some (UnderscoreExit.atBlock 0 (Fn._Exit.b0 π) v m s) := by
    rw [Thread.enterFn_of_func hf, Thread.enter_of_blocks hf rfl]
    rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain rfl := Option.some.inj (ht.symm.trans taskEntry.current)
  obtain ⟨w, path, num, status⟩ := UnderscoreExit.setup entry v m s
  exact CallsInvariant.steps (fun loc => loc.enterFn entered) path
    (UnderscoreExit.endpoint entry ready num status)

example : Fn._Exit.code.relocs = [] ∧ Fn._Exit.code.instrs[2]? = some (0x8, 2) := by decide

example : Fn._Exit.live 1 &&& (1 <<< 7) ≠ 0 := by decide

example : ((BitVec.ofInt 32 (-1)).setWidth 8).toNat = 255 ∧
    ((0x1234 : BitVec 32).setWidth 8).toNat = 0x34 ∧ ((0 : BitVec 32).setWidth 8).toNat = 0 := by
  decide

example (img : Image KernelData) (c) (o) (rs) : ¬(underscoreExitSpec img).post c o rs := id

example (img : Image KernelData) (c) (tid : Tid) (u : Thread KernelData) (s : KernelState) :
    ¬(underscoreExitSpec img).exit c tid u [(s, .reply [])] := by
  rintro ⟨h, -⟩
  simp at h

end LinuxUserProofs.Musl
