import LinuxUserProofs.Musl.InitTls.MappedSuccess
import LinuxUserProofs.Musl.InitTls.MappedThreadPointer

namespace LinuxUserProofs.Musl.InitTls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM

theorem readable_of_mem_reads {c s code layout writes}
    (ok : InitTlsOk s code c layout writes) {r : Range} (hr : r ∈ c.reads s) :
    Readable c.mem r.1 r.2 := by
  simp only [InitTlsCall.reads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hr
  rcases hr with ((rfl | rfl | rfl) | ⟨p, hp, rfl⟩) | h
  · exact ok.ret
  · exact ok.aux
  · exact ok.sysinfo
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact (ok.phdrs i hi).2.1
  · split at h
    next present =>
      rcases List.mem_singleton.mp h with rfl
      exact ok.image present
    next => contradiction

private theorem mapped_of_located {sp : AddressSpace} {a : Nat}
    (h : (Memory.location sp a).isSome) : ∃ mp, sp.mappingAt? a = some mp := by
  cases hm : sp.mappingAt? a with
  | some mp => exact ⟨mp, rfl⟩
  | none =>
    change (Option.map _ ((sp.mappingAt? a).bind _)).isSome at h
    rw [hm] at h
    contradiction

theorem allocatedGeometry {img : Image KernelData} {c : InitTlsCall} {s : InitTlsSyms} {y : State img}
    {tid stack regs addr mapped}
    (start : MmapEntry c s y.machine.external tid regs)
    (hp : PendingCall y tid "__init_tls" 19 20 stack regs)
    (ok : InitTlsOk s img.code c (TlsNeedsMapping s img.code c) (c.staticWrites s))
    (images : TlsMmapCode img.code c.mem (Memory.space c.mem))
    (allocated : c.Allocated s y.machine addr mapped) :
    MappedWritesOk c s img.code (BitVec.ofNat 64 addr) mapped ∧
      MappedThreadPointer.MappedTpOk c s img.code mapped (BitVec.ofNat 64 addr) ∧
      (∀ {a n}, Readable c.mem a n → Readable mapped a n) ∧
      (∀ {a bits}, Readable c.mem a (bits / 8) →
        memLoad mapped a bits = memLoad y.machine.external a bits) := by
  obtain ⟨space, backing, oldSpace, _, _, ready, _, _⟩ := allocated_space start hp ok images allocated
  obtain ⟨aligned, low, empty, cover, pos⟩ := allocated_geometry allocated ok.fits
  rw [oldSpace] at empty
  have userTop : Syscalls.Memory.Range.taskSize ≤ Memory.userLimit := by decide +kernel
  have userLow := Nat.le_trans low userTop
  let block := BitVec.ofNat 64 addr
  let len := (c.tlsSize s).toNat
  have read {a n} (h : Readable c.mem a n) : Readable mapped a n :=
    ⟨h.1, fresh_accessible space empty pos h.2⟩
  have apart {a b n k} (ra : Readable c.mem a n) (rb : Readable c.mem b k)
      (h : Apart c.mem a n b k) : Apart mapped a n b k :=
    fresh_apart space empty pos rfl ra.1 rb.1 (.of_accessible ra.2) (.of_accessible rb.2) h
  have blockApart {a n} (h : Readable c.mem a n) : Apart mapped a n block len :=
    fresh_block_apart space empty pos aligned rfl cover userLow ok.fits.fresh h.1 (.of_accessible h.2)
  have codeMap (x) (hx : x ∈ img.code) :=
    mapped_of_located (ok.fits.codeMapped x hx)
  have toNat : block.toNat = addr := by
    change addr % 2^64 = addr
    have : addr + Memory.Range.byteLength (c.tlsSize s) ≤ 2^47 := userLow
    exact Nat.mod_eq_of_lt (by omega)
  have written : MappedWritesOk c s img.code block mapped := by
    refine ⟨?_, ?_, ?_, toNat ▸ aligned, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hs | hb
      · obtain ⟨rd, wr, inj⟩ := ok.written w hs
        refine ⟨read rd, ⟨wr.1, fresh_accessible space empty pos wr.2.1, ?_⟩,
          fresh_injective space empty pos rfl rd.1 (.of_accessible rd.2) inj⟩
        intro x hx
        apply fresh_apart space empty pos rfl (by have := ok.codeLow x hx; omega) wr.1
          _ (.of_accessible rd.2) (wr.2.2 x hx)
        intro i hi
        have : i = 0 := by omega
        subst i
        exact codeMap x hx
      · obtain rfl := List.mem_singleton.mp hb
        exact ⟨fresh_block_readable space empty pos aligned rfl cover userLow,
          fresh_block_writable space empty pos aligned rfl cover userLow ok.fits.fresh
            (fun x hx => ⟨ok.codeLow x hx, codeMap x hx⟩),
          fresh_block_injective space empty pos aligned rfl cover userLow⟩
    · apply List.pairwise_append.mpr
      refine ⟨ok.writesApart.imp_of_mem (fun ha hb => apart (ok.written _ ha).1 (ok.written _ hb).1),
        List.pairwise_singleton _ _, ?_⟩
      intro w hw b hb
      obtain rfl := List.mem_singleton.mp hb
      exact blockApart (ok.written w hw).1
    · intro r hr w hw
      have rd := readable_of_mem_reads ok hr
      rcases List.mem_append.mp hw with hs | hb
      · exact apart rd (ok.written w hs).1 (ok.readsApart r hr w hs)
      · obtain rfl := List.mem_singleton.mp hb
        exact blockApart rd
    · rw [toNat]
      exact Nat.le_trans (Nat.add_le_add_left cover _) low
  refine ⟨written, ⟨written.written, written.apart, read ok.ret, read ok.sysinfo,
    ?_, written.aligned, written.fits, ready⟩, @read, ?_⟩
  · intro r hr
    apply written.readsApart
    rcases List.mem_cons.mp hr with rfl | h
    · simp [InitTlsCall.reads]
    · obtain rfl := List.mem_singleton.mp h
      simp [InitTlsCall.reads]
  · intro a bits h
    exact fresh_load space empty pos ok.fits.fresh oldSpace backing h.1 (.of_accessible h.2)

end LinuxUserProofs.Musl.InitTls
