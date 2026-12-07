import LinuxUser.Syscalls
import LinuxUserProofs.Memory

open LinuxUser LinuxUser.Syscalls

namespace LinuxUserProofs.Syscalls

variable {cpu : CpuInfo}

private theorem run_eq (kernel : KernelData) (answers : List Answer)
    (body : SysM (BitVec 64)) :
    run kernel answers body cpu = (do
      let (value, context) ← body.run { kernel, answers, cpu }
      if !context.answers.isEmpty then throw (.input .extra)
      return { outcome := .returns value, kernel := context.kernel, events := context.events }) := by
  unfold run runOutcome
  simp only [Functor.map, StateT.map, StateT.run]
  cases body { kernel, answers, cpu } with
  | error error => rfl
  | ok value => rfl

private theorem mmap_supported_anonymous (arguments : Memory.Mmap.Arguments)
    (supported : Memory.Mmap.supported arguments = true) :
    arguments.hasFlag Memory.Mmap.Arguments.MAP_ANONYMOUS = true := by
  simp only [Memory.Mmap.supported, Bool.and_eq_true] at supported
  exact supported.1.1

private theorem and_eq_false_not_both {first second : Bool}
    (false : (first && second) = false) :
    ¬ (first = true ∧ second = true) := by
  cases first <;> cases second <;> simp_all

theorem mmap_read_toAnswers (kernel : KernelData)
    (arguments : Memory.Mmap.Arguments) {form : Memory.Mmap.Form}
    (choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments form)
    (rest : List Answer) :
    (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments form).run
      { kernel, answers := choice.toAnswers ++ rest, cpu } = .ok (choice, { kernel, answers := rest, cpu }) := by
  cases choice with
  | allocated address =>
    simp [Memory.Mmap.Choice.read, Memory.Mmap.Choice.toAnswers, readAnswer, address.property]
    rfl
  | failed error allowed =>
    cases replaces : arguments.replaces <;>
      simp [Memory.Mmap.Choice.read, Memory.Mmap.Choice.toAnswers, readAnswer, replaces] <;>
      rw [dite_eq_left (by simpa using allowed)] <;> rfl
  | failedAfterUnmap error replaces allowed =>
    simp [Memory.Mmap.Choice.read, Memory.Mmap.Choice.toAnswers, readAnswer, replaces]
    rw [dite_eq_left (by simpa using allowed)]
    rfl

theorem munmap_read_toAnswers (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (choice : Memory.Munmap.Choice space arguments) (rest : List Answer) :
    (Memory.Munmap.Choice.read space arguments).run { kernel, answers := choice.toAnswers ++ rest, cpu } =
      .ok (choice, { kernel, answers := rest, cpu }) := by
  cases choice with
  | released => rfl
  | failed error allowed =>
    simp [Memory.Munmap.Choice.read, Memory.Munmap.Choice.toAnswers, readAnswer, allowed]
    rfl

theorem mmap_read_sound (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    {form : Memory.Mmap.Form} (answers : List Answer)
    (choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments form)
    (next : Context)
    (accepted : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments form).run
      { kernel, answers := answers, cpu } = .ok (choice, next)) :
    next.kernel = kernel ∧ answers = choice.toAnswers ++ next.answers := by
  cases answers with
  | nil => cases accepted
  | cons answer rest =>
    cases answer with
    | value address =>
      by_cases candidate : arguments.Candidate (LinuxUserProofs.Memory.space kernel) kernel.placementFloor address
      · simp [Memory.Mmap.Choice.read, readAnswer, candidate] at accepted
        cases accepted
        exact ⟨rfl, rfl⟩
      · simp [Memory.Mmap.Choice.read, readAnswer, candidate] at accepted
        cases accepted
    | flag value => cases accepted
    | bytes value | yield | ok | interrupt => cases accepted
    | error error =>
      cases replaces : arguments.replaces with
      | false =>
        by_cases allowed : form.mayFailWith arguments error = true
        · simp [Memory.Mmap.Choice.read, readAnswer, replaces, allowed] at accepted
          cases accepted
          simp [Memory.Mmap.Choice.toAnswers, replaces]
        · simp [Memory.Mmap.Choice.read, readAnswer, replaces, allowed] at accepted
          cases accepted
      | true =>
        cases rest with
        | nil => simp [Memory.Mmap.Choice.read, readAnswer, replaces] at accepted; cases accepted
        | cons second rest =>
          cases second with
          | value value => simp [Memory.Mmap.Choice.read, readAnswer, replaces] at accepted; cases accepted
          | error error => simp [Memory.Mmap.Choice.read, readAnswer, replaces] at accepted; cases accepted
          | flag late =>
            cases late with
            | false =>
              by_cases allowed : form.mayFailWith arguments error = true
              · simp [Memory.Mmap.Choice.read, readAnswer, replaces, allowed] at accepted
                cases accepted
                simp [Memory.Mmap.Choice.toAnswers, replaces]
              · simp [Memory.Mmap.Choice.read, readAnswer, replaces, allowed] at accepted
                cases accepted
            | true =>
              by_cases allowed :
                  form.mayFailAfterUnmapWith (LinuxUserProofs.Memory.space kernel) arguments error = true
              · simp [Memory.Mmap.Choice.read, readAnswer, replaces, allowed] at accepted
                cases accepted
                simp [Memory.Mmap.Choice.toAnswers]
              · simp [Memory.Mmap.Choice.read, readAnswer, replaces, allowed] at accepted
                cases accepted
          | bytes value | yield | ok | interrupt =>
            simp [Memory.Mmap.Choice.read, readAnswer, replaces] at accepted
            cases accepted

theorem munmap_read_sound (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (answers : List Answer)
    (choice : Memory.Munmap.Choice space arguments) (next : Context)
    (accepted : (Memory.Munmap.Choice.read space arguments).run { kernel, answers := answers, cpu } = .ok (choice, next)) :
    next.kernel = kernel ∧ next.events = [] ∧
      answers = choice.toAnswers ++ next.answers := by
  cases answers with
  | nil => cases accepted
  | cons answer rest =>
    cases answer with
    | value value =>
      cases value with
      | zero => cases accepted; exact ⟨rfl, rfl, rfl⟩
      | succ value => cases accepted
    | error error =>
      by_cases allowed : Memory.Munmap.mayFailWith space arguments error = true
      · simp [Memory.Munmap.Choice.read, readAnswer, allowed] at accepted
        cases accepted
        exact ⟨rfl, rfl, rfl⟩
      · simp [Memory.Munmap.Choice.read, readAnswer, allowed] at accepted
        cases accepted
    | flag value => cases accepted
    | bytes value | yield | ok | interrupt => cases accepted

theorem mmap_execute_answers (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
      (Memory.Mmap.Form.ofAnonymous arguments)) (rest : List Answer)
    (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (present : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel)) :
    (Memory.Mmap.execute arguments).run { kernel, answers := choice.toAnswers ++ rest, cpu } =
      .ok ((Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) (LinuxUserProofs.Memory.space kernel) arguments choice).value,
        ⟨(Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) (LinuxUserProofs.Memory.space kernel) arguments choice).kernel, rest, [], none, cpu⟩) := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [KernelData.currentSpace?, taskFound] at present
  | some task =>
    replace apic : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apic
    simp [Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound, present,
      LinuxUserProofs.Memory.spaceId, supported, anonymous, apicSafe]
    change ((Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run
      { kernel, answers := choice.toAnswers ++ rest, cpu } >>= _) = _
    rw [mmap_read_toAnswers]
    rfl

theorem munmap_execute_answers (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (choice : Memory.Munmap.Choice (LinuxUserProofs.Memory.space kernel) arguments) (rest : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (present : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel)) :
    (Memory.Munmap.execute arguments).run { kernel, answers := choice.toAnswers ++ rest, cpu } =
      .ok ((Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments choice).value,
        ⟨(Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments choice).kernel, rest, [], none, cpu⟩) := by
  cases taskFound : kernel.currentTask? with
  | none => simp [KernelData.currentSpace?, taskFound] at present
  | some task =>
    replace apic : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    simp [Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound, present,
      LinuxUserProofs.Memory.spaceId, apic]
    change ((Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := choice.toAnswers ++ rest, cpu } >>= _) = _
    rw [munmap_read_toAnswers]
    rfl

theorem mmap_execute_kernel (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (packet : List Answer) (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (value : BitVec 64) (context : Context)
    (ran : (Memory.Mmap.execute arguments).run { kernel, answers := packet, cpu } =
      .ok (value, context)) :
    ∃ choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments),
      context.kernel = (Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel)
        (LinuxUserProofs.Memory.space kernel) arguments choice).kernel := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
      supported, anonymous] at ran <;> cases ran
  | some task =>
    have apicTask : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apicTask
    cases spaceFound : kernel.currentSpace? with
    | none => simp [Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
        supported, anonymous, apicSafe, spaceFound] at ran <;> cases ran
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run
          { kernel, answers := packet, cpu } with
      | error error => simp [getCurrentTask, getAddressSpace, taskFound, resolved,
          Memory.Mmap.execute, supported, anonymous, apicSafe, decoded] at ran <;> cases ran
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        have sound := mmap_read_sound kernel arguments _ choice next decoded
        refine ⟨choice, ?_⟩
        rw [sound.2, mmap_execute_answers kernel arguments choice next.answers supported apic
          resolved] at ran
        cases ran
        rfl

theorem munmap_execute_kernel (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (packet : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (value : BitVec 64) (context : Context)
    (ran : (Memory.Munmap.execute arguments).run { kernel, answers := packet, cpu } =
      .ok (value, context)) :
    ∃ choice : Memory.Munmap.Choice (LinuxUserProofs.Memory.space kernel) arguments,
      context.kernel = (Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments
        choice).kernel := by
  cases taskFound : kernel.currentTask? with
  | none => simp [Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace,
      taskFound] at ran <;> cases ran
  | some task =>
    have apicTask : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound,
        spaceFound] at ran <;> cases ran
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := packet, cpu } with
      | error error => simp [getCurrentTask, getAddressSpace, taskFound, resolved,
          Memory.Munmap.execute, untagged, apicTask, decoded] at ran <;> cases ran
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        have sound := munmap_read_sound kernel _ _ _ choice next decoded
        refine ⟨choice, ?_⟩
        rw [sound.2.2, munmap_execute_answers kernel arguments choice next.answers apic untagged
          resolved] at ran
        cases ran
        rfl

theorem mmap_run_answers (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
      (Memory.Mmap.Form.ofAnonymous arguments))
    (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (present : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel)) :
    run kernel choice.toAnswers (Memory.Mmap.execute arguments) cpu =
      .ok (Memory.Mmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) (LinuxUserProofs.Memory.space kernel) arguments choice).toResult := by
  rw [run_eq]
  rw [← List.append_nil choice.toAnswers,
    mmap_execute_answers kernel arguments choice [] supported apic present]
  rfl

theorem munmap_run_answers (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (choice : Memory.Munmap.Choice (LinuxUserProofs.Memory.space kernel) arguments)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (present : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel)) :
    run kernel choice.toAnswers (Memory.Munmap.execute arguments) cpu =
      .ok (Memory.Munmap.effect kernel (LinuxUserProofs.Memory.spaceId kernel) arguments choice).toResult := by
  rw [run_eq]
  rw [← List.append_nil choice.toAnswers,
    munmap_execute_answers kernel arguments choice [] apic untagged present]
  rfl

theorem munmap_run_present (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (packet : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (result : Result)
    (success : run kernel packet (Memory.Munmap.execute arguments) cpu = .ok result) :
    kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
  cases spaceFound : kernel.currentSpace? with
  | none =>
    cases taskFound : kernel.currentTask? with
    | none => simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask,
        getAddressSpace, taskFound] at success <;> cases success
    | some task =>
      replace apic : kernel.driverProtects task.space arguments.address.toNat
          (Memory.Range.byteLength arguments.length) = false := by
        simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
          Option.map_some, Option.getD_some] using apic
      simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask,
        getAddressSpace, taskFound, spaceFound] at success <;> cases success
  | some space => simp [LinuxUserProofs.Memory.space, spaceFound]

theorem mmap_run_success (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (packet : List Answer)
    (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (result : Result)
    (success : run kernel packet (Memory.Mmap.execute arguments) cpu = .ok result) :
    ∃ choice : Memory.Mmap.Choice (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments),
      packet = choice.toAnswers := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
      supported, anonymous] at success; cases success
  | some task =>
    replace apic : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
        supported, anonymous, apicSafe, spaceFound] at success; cases success
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run
          { kernel, answers := packet, cpu } with
      | error error => simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq,
          Memory.Mmap.execute, supported, anonymous, apicSafe, decoded] at success; cases success
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        have sound := mmap_read_sound kernel arguments _ choice next decoded
        obtain ⟨nextKernel, answers, events⟩ := next
        cases rest : answers with
        | nil => exact ⟨choice, by simpa only [rest, List.append_nil] using sound.2⟩
        | cons answer tail =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded,
            applyEffect, rest] at success
          cases success

theorem munmap_run_success (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (packet : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (result : Result)
    (success : run kernel packet (Memory.Munmap.execute arguments) cpu = .ok result) :
    ∃ choice : Memory.Munmap.Choice (LinuxUserProofs.Memory.space kernel) arguments,
      packet = choice.toAnswers := by
  have present := munmap_run_present kernel arguments packet apic untagged result success
  cases taskFound : kernel.currentTask? with
  | none => simp [KernelData.currentSpace?, taskFound] at present
  | some task =>
    have apicTask : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    cases decoded : (Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := packet, cpu } with
    | error error =>
      simp [getCurrentTask, getAddressSpace, taskFound, present, run_eq, Memory.Munmap.execute, untagged,
        apicTask, decoded] at success
      cases success
    | ok pair =>
      obtain ⟨choice, next⟩ := pair
      have sound := munmap_read_sound kernel _ _ _ choice next decoded
      obtain ⟨nextKernel, answers, events⟩ := next
      cases rest : answers with
      | nil => exact ⟨choice, by simpa only [rest, List.append_nil] using sound.2.2⟩
      | cons answer tail =>
        simp [getCurrentTask, getAddressSpace, taskFound, present, run_eq, Memory.Munmap.execute, untagged,
          apicTask, decoded, applyEffect, rest] at success
        cases success

end LinuxUserProofs.Syscalls
