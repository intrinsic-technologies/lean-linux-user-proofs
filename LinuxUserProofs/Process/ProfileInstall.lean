import LinuxUserProofs.Process.GeneratedStep
import LinuxUserProofs.Process.ScheduleFrame

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated LinuxUserProofs.TwoProcessFrame

def HostControls (template : ThreadContext) (j s : KernelState) : Prop :=
  norm (attemptState (template.installUser j) []) = norm (attemptState (template.installUser s) [])

private theorem norm_install {j s : KernelState} {template : ThreadContext}
    (controls : HostControls template j s) (saved : ThreadContext) :
    norm (attemptState (saved.installUser j) []) = norm (attemptState (saved.installUser s) []) :=
  congrArg (fun c : X86.State Unit => norm (saved.installUser c)) controls

theorem profileEntry_of_switch {j u s : KernelState} {gate tid outgoing incoming saved es left right reads facts}
    (switch : UserSwitch j u gate tid outgoing incoming saved es)
    (savedEq : saved = ThreadContext.capture s) (ring : s.CPL = 3) (template : ThreadContext)
    (controls : HostControls template j s)
    (ext : ChildExternal tid left right facts u.external s.external)
    (nip : reads.nip = true → saved.RIP = s.Next_IP)
    (cr2 : reads.cr2 = true → j.CR2 = s.CR2)
    (event : reads.user = true → j.Current_Event = .No_Event)
    (ce : j.Concurrent_Exception.valid = true → j.Concurrent_Exception.vector = s.Concurrent_Exception.vector) :
    ProfileEntry tid left right reads facts u s := by
  have state := switch.installed
  have restored : norm (attemptState (saved.installUser s) []) = norm (attemptState s []) := by
    have self : (ThreadContext.capture s).install s = s := rfl
    simp only [savedEq,ThreadContext.installUser,self,← ring]
    rfl
  refine ⟨⟨?_,ext,?_,?_,?_,?_⟩,by rw [switch.active]; rfl⟩
  · calc
      norm (attemptState u []) = norm (attemptState (saved.installUser j) []) := by
        have fields := congrArg (fun m : KernelState => norm (attemptState m [])) state
        exact fields
      _ = _ := (norm_install controls saved).trans restored
  · exact fun flag => (congrArg (fun m : KernelState => m.Next_IP) state).trans (nip flag)
  · exact fun flag => (congrArg (fun m : KernelState => m.CR2) state).trans (cr2 flag)
  · intro valid
    have pending : u.Concurrent_Exception.valid = j.Concurrent_Exception.valid := by
      have h := congrArg (fun m : KernelState => m.Concurrent_Exception.valid) state
      exact h
    exact (congrArg (fun m : KernelState => m.Concurrent_Exception.vector) state).trans
      (ce (pending.symm.trans valid))

  · intro flag
    exact ⟨congrArg (fun m : KernelState => m.CPL) state,
      (congrArg (fun m : KernelState => m.Current_Event) state).trans (event flag)⟩

end LinuxUserProofs.EngineProjection
