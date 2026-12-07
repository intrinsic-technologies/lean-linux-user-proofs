import LinuxUserProofs.VM.GrowthSite
import LinuxUserProofs.Step.Growth.StoreFault

namespace LinuxUserProofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs.Platform

def Thread.RegWordIs (K : Knows) (th : Thread KernelData) (i : Nat) (word : BitVec 64) : Prop :=
  ∃ j, (i, j) ∈ K th ∧ th.cursor.scope[j]?.map (Value.get 64) = some word

theorem Thread.RegIs.toRegWordIs {K th i v} (h : Thread.RegIs K th i v) :
    Thread.RegWordIs K th i (v.get 64) := by
  obtain ⟨j, member, value⟩ := h
  exact ⟨j, member, by rw [value]; rfl⟩

theorem Thread.RegWordIs.gpr {K th} {b : BitVec 1} {r : BitVec 3} {v : BitVec 64}
    (h : Thread.RegWordIs K th (gprNumber 0 b r).toNat v) {s : KernelState}
    (regs : At (K th) th.cursor.scope s) :
    (Operand.reg (gprNumber 0 b r) : Operand 64).read s = v := by
  obtain ⟨j, member, word⟩ := h
  obtain ⟨hj, value⟩ := regs _ _ member
  rw [Vector.getElem?_eq_getElem hj, Option.map_some, value, Reg.ofIndex_gprNumber] at word
  exact (Value.get_mk64 _).symm.trans (Option.some.inj word)

inductive StorePageFault (sp : AddressSpace) (addr : BitVec 64) (pf : Bool) : Bool → Prop where
  | unmapped : sp.mappingAt? addr.toNat = none → StorePageFault sp addr pf false
  | denied (m : AddressSpace.Mapping) : sp.mappingAt? addr.toNat = some m →
      m.pagePermissions.write = false → StorePageFault sp addr pf (m.present && m.pagePermissions.allows .read && pf)

structure StoreShape where
  bytes : List UInt8
  width : Nat
  positive : 0 < width
  addr : BitVec 64
  facts : Knows → Thread KernelData → Prop
  short : bytes.length < 2^32
  accepted : refusalFree bytes = true
  skip : Nat
  trace : List (String × String)

structure StoreForm extends StoreShape where
  fault {K th} (operands : facts K th) (tsc : BitVec 64) (pf : Bool) (s : KernelState)
      (regs : At (K th) th.cursor.scope s) (store : th.cursor.store = s.external)
      (ready : ReadyMidRepAt tsc pf s) (plain : notRepString bytes = true → s.Repeat_String_Operation = false)
      (code : CodeAt s.external s.RIP bytes) (low : s.RIP.toNat + bytes.length ≤ Memory.userLimit)
      (tid : Tid) (task : Task) (space : AddressSpace) (current : s.external.current = some tid)
      (entry : s.external.task? tid = some task) (user : task.phase = .user)
      (bound : addr.toNat + width ≤ Memory.userLimit)
      (page : width ≤ BackingStore.pageSize - addr.toNat % BackingStore.pageSize)
      (selected : s.external.currentSpace? = some space) {present : Bool}
      (failure : StorePageFault space addr pf present) :
      StepAt tsc pf s (afterPageFault (storeAccessFaultState s bytes.length skip trace) tid task addr (if present then 7 else 6))
  high {K th} (operands : facts K th) (tsc : BitVec 64) (pf : Bool) (s : KernelState)
      (regs : At (K th) th.cursor.scope s) (store : th.cursor.store = s.external)
      (ready : ReadyMidRepAt tsc pf s) (plain : notRepString bytes = true → s.Repeat_String_Operation = false)
      (code : CodeAt s.external s.RIP bytes) (low : s.RIP.toNat + bytes.length ≤ Memory.userLimit)
      (last : 0xfffffffffffff000#64 ≤ addr) :
      letI := Profile.bindings tsc
      ∃ u, X86.Machine.step s (Attempt.translation pf) Attempt.delivery =
        some (.failed (.externalFailure "linux-user: address outside the lower canonical range") u)

structure StoreEndpoint extends StoreShape where
  unmapped {K th} (operands : facts K th) (tsc : BitVec 64) (pf : Bool) (s : KernelState)
      (regs : At (K th) th.cursor.scope s) (store : th.cursor.store = s.external)
      (ready : ReadyMidRepAt tsc pf s) (plain : notRepString bytes = true → s.Repeat_String_Operation = false)
      (code : CodeAt s.external s.RIP bytes) (low : s.RIP.toNat + bytes.length ≤ Memory.userLimit)
      (tid : Tid) (task : Task) (space : AddressSpace) (current : s.external.current = some tid)
      (entry : s.external.task? tid = some task) (user : task.phase = .user)
      (bound : addr.toNat + width ≤ Memory.userLimit)
      (page : width ≤ BackingStore.pageSize - addr.toNat % BackingStore.pageSize)
      (selected : s.external.currentSpace? = some space) (hole : space.mappingAt? addr.toNat = none) :
      StepAt tsc pf s (afterPageFault (storeAccessFaultState s bytes.length skip trace) tid task addr 6)

theorem StoreForm.unmapped (f : StoreForm) {K th} (operands : f.facts K th) (tsc : BitVec 64) (pf : Bool) (s : KernelState)
      (regs : At (K th) th.cursor.scope s) (store : th.cursor.store = s.external)
      (ready : ReadyMidRepAt tsc pf s) (plain : notRepString f.bytes = true → s.Repeat_String_Operation = false)
      (code : CodeAt s.external s.RIP f.bytes) (low : s.RIP.toNat + f.bytes.length ≤ Memory.userLimit)
      (tid : Tid) (task : Task) (space : AddressSpace) (current : s.external.current = some tid)
      (entry : s.external.task? tid = some task) (user : task.phase = .user)
      (bound : f.addr.toNat + f.width ≤ Memory.userLimit)
      (page : f.width ≤ BackingStore.pageSize - f.addr.toNat % BackingStore.pageSize)
      (selected : s.external.currentSpace? = some space) (hole : space.mappingAt? f.addr.toNat = none) :
      StepAt tsc pf s (afterPageFault (storeAccessFaultState s f.bytes.length f.skip f.trace) tid task f.addr 6) :=
  f.fault (present := false) operands tsc pf s regs store ready plain code low tid task space current entry user bound page selected (.unmapped hole)

abbrev StoreForm.toEndpoint (f : StoreForm) : StoreEndpoint :=
  ⟨f.toStoreShape, @f.unmapped⟩

instance : Coe StoreForm StoreEndpoint := ⟨StoreForm.toEndpoint⟩

def StoreShape.UnmappedFetch (f : StoreShape) : Prop :=
  ∀ {K th}, f.facts K th → ∀ tsc pf (s : KernelState), At (K th) th.cursor.scope s →
    th.cursor.store = s.external → ReadyMidRepAt tsc pf s →
    (notRepString f.bytes = true → s.Repeat_String_Operation = false) →
    CodeAt s.external s.RIP f.bytes → s.RIP.toNat + f.bytes.length ≤ Memory.userLimit →
    ∀ space : AddressSpace, f.addr.toNat + f.width ≤ Memory.userLimit →
    f.width ≤ BackingStore.pageSize - f.addr.toNat % BackingStore.pageSize →
    s.external.currentSpace? = some space → space.mappingAt? f.addr.toNat = none →
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    X86.Helpers.Fetch_And_Execute.run (beforeFetch s) =
      some (.error (.raised (.Exception_Info (writePageFault f.addr))),
        storeAccessFaultState s f.bytes.length f.skip f.trace)

def StoreEndpoint.ofFetch (f : StoreShape) (decode : f.UnmappedFetch) : StoreEndpoint where
  toStoreShape := f
  unmapped operands tsc pf s regs store ready plain code low tid task sp current entry user bound page selected hole := by
    letI := Profile.bindings tsc
    letI := Attempt.translation pf
    letI := Attempt.delivery
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    letI := stringModel tsc pf
    have h : ReadyMidRep s := ready
    have core := h.readyToStepCore
    let u := storeAccessFaultState s f.bytes.length f.skip f.trace
    have atFault : ReadyToStepCore u :=
      ⟨core.cs,core.lma,core.cr4,core.debug,core.aet,core.event,core.active,core.sti,core.movss,
        core.singleStep,core.taskSwitch,core.breakpoint,core.busLock,core.tf,core.rf⟩
    exact step_of_fetchAndExecute_fault s u _ core (writePageFault f.addr)
      (decode operands tsc pf s regs store ready plain code low sp bound page selected hole)
      (handle_pf_linuxUser tsc u tid task f.addr 6 atFault rfl h.modelReady.cr0 h.modelReady.cpl
        current entry user)

def StoreForm.dtv (rbp : BitVec 64) : StoreForm where
  bytes := [0x48, 0x89, 0x45, 0xf8]
  width := 8
  positive := by decide
  addr := rbp - 8
  facts K th := Thread.RegWordIs K th 5 rbp
  short := by decide
  accepted := by decide +kernel
  skip := 464
  trace := []
  fault base tsc pf s regs _ ready plain code low t task space current entry user bound page selected _ failure := by
    have eq : AddrMode.reg64 5 s = rbp := base.gpr (b := 0) (r := 5) regs
    have h := ready.ready (plain (by decide +kernel))
    cases failure with
    | unmapped hole =>
      change StepAt _ _ s (afterPageFault (accessFaultState s 4 464) t task (rbp - (8 : BitVec 64)) 6)
      simpa only [eq] using mov_rbp_disp8_unmapped tsc pf s t task space h current entry user code low
        (eq ▸ bound) (eq ▸ page) selected (eq ▸ hole)
    | denied m mapped denied =>
      change StepAt _ _ s (afterPageFault (accessFaultState s 4 464) t task (rbp - (8 : BitVec 64)) _)
      simpa only [eq] using mov_rbp_disp8_denied tsc pf s t task space m h current entry user code low
        (eq ▸ bound) (eq ▸ page) selected (eq ▸ mapped) denied
  high base tsc pf s regs _ ready plain code low last := by
    have eq : AddrMode.reg64 5 s = rbp := base.gpr (b := 0) (r := 5) regs
    exact mov_rbp_disp8_high tsc pf s (ready.ready (plain (by decide +kernel))) code low (eq ▸ last)

end LinuxUserProofs.VM
