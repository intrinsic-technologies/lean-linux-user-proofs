import LinuxUserProofs.Musl.InitLibc.SecurePoll
import LinuxUserProofs.VM.AccessBacking

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

private theorem copyWalkEq
    {walk : AddressSpace → BackingStore → Nat → Nat → Nat → List UInt8 → CopyStringResult}
    {sp sp' : AddressSpace} {a : Nat} {b b' : BackingStore} {last : Nat}
    (step : ∀ (sp : AddressSpace) store n i acc, walk sp store a (n+1) i acc =
      (if !AddressSpace.isUserAddress (a+i) then .error .badAddress else
        match sp.readByte? store .read (a+i) with
        | none => .error .badAddress
        | some v => if v = 0 then .copied acc.reverse else walk sp store a n (i+1) (v :: acc)))
    (empty : ∀ (sp : AddressSpace) store i acc, walk sp store a 0 i acc = .error .nameTooLong)
    (bytes : ∀ i ≤ last, sp'.readByte? b' .read (a+i) = sp.readByte? b .read (a+i))
    (nul : ∀ v, sp.readByte? b .read (a+last) = some v → v = 0)
    (n i : Nat) (acc : List UInt8) (le : i ≤ last) :
    walk sp' b' a n i acc = walk sp b a n i acc := by
  induction n generalizing i acc with
  | zero => rw [empty, empty]
  | succ n ih =>
    rw [step, step, bytes i le]
    split
    · rfl
    · split
      · rfl
      · rename_i v hv
        split
        · rfl
        · next nonzero =>
            apply ih
            apply Classical.byContradiction
            intro past
            exact nonzero (nul v (by rwa [show last = i by omega]))

theorem copyPathEq {sp sp' : AddressSpace} {b b' : BackingStore} {a last : Nat}
    (bytes : ∀ i ≤ last, sp'.readByte? b' .read (a+i) = sp.readByte? b .read (a+i))
    (nul : ∀ v, sp.readByte? b .read (a+last) = some v → v = 0) :
    copyPath sp' b' a = copyPath sp b a := by
  have eq : copyString sp' b' a pathMax = copyString sp b a pathMax := by
    unfold copyString
    apply copyWalkEq (last := last) (sp := sp) (sp' := sp') (b := b) (b' := b') (a := a) (n := pathMax) (i := 0) (acc := [])
    · intros; rfl
    · intros; rfl
    · exact bytes
    · exact nul
    · omega
  simp only [copyPath, eq]

theorem prefixEq {sp sp' : AddressSpace} {b b' : BackingStore} {a last : Nat}
    (bytes : ∀ i ≤ last, sp'.readByte? b' .read (a+i) = sp.readByte? b .read (a+i))
    (nul : ∀ v, sp.readByte? b .read (a+last) = some v → v = 0)
    (n i : Nat) (le : i ≤ last) :
    let xs := (sp'.readPrefix b' .read (a+i) n).bytes
    let ys := (sp.readPrefix b .read (a+i) n).bytes
    xs.idxOf? 0 = ys.idxOf? 0 ∧ (ys.idxOf? 0 = none → xs.length = ys.length) := by
  induction n generalizing i with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    dsimp only
    simp only [AddressSpace.readPrefix, bytes i le]
    split
    · exact ⟨rfl, fun _ => rfl⟩
    · split
      · exact ⟨rfl, fun _ => rfl⟩
      · rename_i v hv
        by_cases zero : v = 0
        · simp [zero,List.idxOf?_cons]
        · have next : i+1 ≤ last := by
            apply Classical.byContradiction
            intro past
            exact zero (nul v (by rwa [show last = i by omega]))
          obtain ⟨idx,len⟩ := ih (i+1) next
          rw [Nat.add_assoc]
          simp only [List.idxOf?_cons, beq_iff_eq, zero, ↓reduceIte, idx, List.length_cons]
          exact ⟨True.intro, fun h => congrArg (· + 1) (len (by simpa using h))⟩

theorem kernelByte {k : KernelData} {sp : AddressSpace} {p : BitVec 64}
    (sel : k.currentSpace? = some sp) {n i : Nat} (low : p.toNat + n ≤ Memory.userLimit)
    (hi : i < n) :
    sp.readByte k.backing (p.toNat+i) = storedByte (memLoad k (p + BitVec.ofNat 64 i) 8) 0 := by
  have eq := storedByte_memLoad k (p + BitVec.ofNat 64 i) (n := 8) 0 (by decide)
  have addr := LinuxUserProofs.toNat_add_ofNat low hi
  rw [show p + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 i from BitVec.add_zero _] at eq
  rw [memByte_kernel _ _ (by rw [addr]; omega), addr, ← Memory.readByte_eq] at eq
  simpa only [Machine.Platform.readByte,sel] using eq.symm

theorem optionalByte (sp : AddressSpace) (a : Nat) (b : BackingStore) :
    sp.readByte? b .read a =
      if (sp.resolve a).any (fun cell => cell.1.permissions.allows .read)
      then some (sp.readByte b a) else none := by
  cases eq : sp.resolve a with
  | none => simp [AddressSpace.readByte?,eq]
  | some v =>
    obtain ⟨m, page, off⟩ := v
    simp [AddressSpace.readByte?, AddressSpace.readByte, eq]

theorem SecureOpenAt.withBacking {s : InitLibcSyms} {k : KernelData} {b : BackingStore}
    (h : SecureOpenAt s k) (cursor : b.nextPage = k.backing.nextPage)
    (old : CStringAt k s.devNull devNullPath)
    (newPath : CStringAt {k with backing := b} s.devNull devNullPath) :
    SecureOpenAt s {k with backing := b} := by
  let p := s.devNull
  let last := devNullPath.length
  let dst := {k with backing := b}
  obtain ⟨t,proc,l,sp,tab,fs,ht,hp,hl,hs,hf,hfs,lb,gap⟩ := h.ready
  have hs' : dst.currentSpace? = some sp := hs
  have bytes (i : Nat) (le : i ≤ last) :
      sp.readByte? b .read (p.toNat+i) = sp.readByte? k.backing .read (p.toNat+i) := by
    rw [optionalByte,optionalByte]
    have word : memLoad dst (p + BitVec.ofNat 64 i) 8 = memLoad k (p + BitVec.ofNat 64 i) 8 := by
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact (newPath.2.1 i lt).2.trans (old.2.1 i lt).2.symm
      · exact newPath.2.2.trans old.2.2.symm
    have left := kernelByte hs' old.1.1 (i := i) (by omega : i < last+1)
    have right := kernelByte hs old.1.1 (i := i) (by omega : i < last+1)
    rw [word] at left
    rw [show sp.readByte b (p.toNat+i) = sp.readByte k.backing (p.toNat+i) from left.trans right.symm]
  have nul (v : UInt8) (found : sp.readByte? k.backing .read (p.toNat+last) = some v) : v = 0 := by
    rw [optionalByte] at found
    split at found
    · have val := kernelByte hs old.1.1 (i := last) (Nat.lt_succ_self last)
      rw [old.2.2] at val
      exact (Option.some.inj found).symm.trans val
    · contradiction
  have address : (Open.Arguments.toRequest ⟨s.devNull,devNullFlags,0⟩).pathAddress = p.toNat := rfl
  refine ⟨⟨t,proc,l,sp,tab,fs,ht,hp,hl,hs,hf,hfs,lb,?_⟩, ?_, h.referenced⟩
  · apply gap_of_openTarget_map (k' := dst) gap ?_ (fun _ => rfl) (fun x => {x with backing := b}) rfl rfl
    change Open.prepare dst _ _ = Open.prepare k _ _
    simp only [Open.prepare,show dst.backing = b from rfl,address]
    rw [show copyPath sp b p.toNat = copyPath sp k.backing p.toNat from copyPathEq bytes nul]
  · intro sp' same valid modeled
    cases Option.some.inj (hs'.symm.trans same)
    have access := h.path sp hs valid modeled
    dsimp only at access ⊢
    simp only [address] at access ⊢
    obtain ⟨index,length⟩ := prefixEq bytes nul pathMax 0 (Nat.zero_le last)
    simp only [Nat.add_zero] at index length
    change (match (sp.readPrefix b .read p.toNat pathMax).bytes.idxOf? 0 with | none => _ | some _ => _)
    rw [index]
    split at access
    · rename_i no
      rw [show (sp.readPrefix k.backing .read p.toNat pathMax).bytes.idxOf? 0 = none from no]
      rw [length no]
      exact access.withBacking cursor
    · rename_i n found
      rw [show (sp.readPrefix k.backing .read p.toNat pathMax).bytes.idxOf? 0 = some n from found]
      exact fun bound => (access bound).withBacking cursor

end LinuxUserProofs.Musl
