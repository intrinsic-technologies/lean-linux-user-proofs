import LinuxUserProofs.Musl.InitTls

namespace LinuxUserProofs.Musl.InitTls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM

private def Within (a : BitVec 64) (n : Nat) (w : Range) : Prop :=
  w.1.toNat ≤ a.toNat ∧ a.toNat + n ≤ w.1.toNat + w.2

private theorem readable_of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {a : BitVec 64} {n : Nat} (h : Readable m₀ a n) : Readable m a n :=
  ⟨h.1, Accessible.of_space hs h.2⟩

private theorem writable_of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {code : CodeMap} {a : BitVec 64} {n : Nat} (h : Writable code m₀ a n) : Writable code m a n :=
  ⟨h.1, Accessible.of_space hs h.2.1, fun x hx => (h.2.2 x hx).of_space hs⟩

private theorem injective_of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {S : Nat → Prop} (h : Injective m₀ S) : Injective m S := by
  intro x y hx hy ne cell h1 h2
  rw [hs] at h1 h2
  exact h x y hx hy ne cell h1 h2

private theorem pairwise_mem {α : Type} {R : α → α → Prop} (hs : ∀ x y, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, ne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) ne
    · subst ex; exact h.1 y hy'
    · subst ey; exact hs _ _ (h.1 x hx')
    · exact pairwise_mem hs h.2 x hx' y hy' ne

private theorem apart_sub2 {m : KernelData} {x y a b : BitVec 64} {n k p q : Nat}
    (h : Apart m x n y k) (lx : x.toNat + n ≤ Memory.userLimit) (ly : y.toNat + k ≤ Memory.userLimit)
    (ha : Within a p (x, n)) (hb : Within b q (y, k)) : Apart m a p b q :=
  ((h.sub ly hb.1 hb.2).symm.sub lx ha.1 ha.2).symm

private theorem apart_in {m : KernelData} {W : List Range}
    (hr : ∀ w ∈ W, Readable m w.1 w.2) (hi : ∀ w ∈ W, DestinationInjective m w.1 w.2)
    (hp : W.Pairwise fun w w' => Apart m w.1 w.2 w'.1 w'.2)
    {w w' : Range} (hw : w ∈ W) (hw' : w' ∈ W) {a b : BitVec 64} {n k : Nat}
    (ha : Within a n w) (hb : Within b k w')
    (hd : w = w' → a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : Apart m a n b k := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  by_cases e : w = w'
  · subst e
    have lw := (hr w hw).1
    exact (hi w hw).apart (by omega) (by omega) (fun i _ => ⟨by omega, by omega⟩)
      (fun j _ => ⟨by omega, by omega⟩) (hd rfl)
  · exact apart_sub2 (pairwise_mem (fun _ _ h => Apart.symm h) hp w hw w' hw' e) (hr w hw).1
      (hr w' hw').1 ⟨a1, a2⟩ ⟨b1, b2⟩

private theorem injective_sub {m : KernelData} {x a : BitVec 64} {n k : Nat}
    (h : DestinationInjective m x n) (ha : Within a k (x, n)) : DestinationInjective m a k :=
  fun p q hp hq ne cell h1 h2 => by
    obtain ⟨a1, a2⟩ := ha
    change x.toNat ≤ a.toNat at a1
    change a.toNat + k ≤ x.toNat + n at a2
    exact h p q ⟨by have := hp.1; omega, by have := hp.2; omega⟩
      ⟨by have := hq.1; omega, by have := hq.2; omega⟩ ne cell h1 h2

private theorem within_le {a b : BitVec 64} {n k : Nat} (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ b.toNat + k) : Within a n (b, k) := ⟨h1, h2⟩

private theorem ne_snd {a b : BitVec 64} {n k : Nat} (h : n ≠ k) {P : Prop} : (a, n) = (b, k) → P :=
  fun e => absurd (congrArg Prod.snd e) h

local macro "wi" : term => `(within_le (by (try dsimp only); omega) (by (try dsimp only); omega))

theorem builtinCopyLayout : BuiltinCopyLayout := by
  intro c s code ok v m cc hsp hdf hwide hrsp hblock htd hlow hhead hlink himage hlen hoff
  have hr : ∀ w ∈ c.writes s, Readable m w.1 w.2 := fun w hw =>
    readable_of_space hsp (ok.written w hw).1
  have hwr : ∀ w ∈ c.writes s, Writable code m w.1 w.2 := fun w hw =>
    writable_of_space hsp (ok.written w hw).2.1
  have hi : ∀ w ∈ c.writes s, DestinationInjective m w.1 w.2 := fun w hw =>
    injective_of_space hsp (ok.written w hw).2.2
  have hp : (c.writes s).Pairwise fun w w' => Apart m w.1 w.2 w'.1 w'.2 :=
    ok.writesApart.imp fun h => h.of_space hsp
  have mF : (c.rsp - 80, 80) ∈ c.writes s := by simp [InitTlsCall.writes]
  have mL : (s.libc + 0x10, 0x20) ∈ c.writes s := by simp [InitTlsCall.writes]
  have mM : (s.mainTls, 48) ∈ c.writes s := by simp [InitTlsCall.writes]
  have mB : (s.builtinTls, builtinTlsSize) ∈ c.writes s := by simp [InitTlsCall.writes]
  have lF : (c.rsp - 80).toNat + 80 ≤ Memory.userLimit := (hr _ mF).1
  have lB : s.builtinTls.toNat + builtinTlsSize ≤ Memory.userLimit := (hr _ mB).1
  have lL : (s.libc + 16).toNat + 32 ≤ Memory.userLimit := (hr _ mL).1
  have lM : s.mainTls.toNat + 48 ≤ Memory.userLimit := (hr _ mM).1
  obtain ⟨-, -, f3, f4, f5⟩ := ok.fits
  change s.builtinTls.toNat + 16 + (c.size s).toNat ≤ (c.td s).toNat at f3
  change (c.td s).toNat + 0xb0 ≤ s.builtinTls.toNat + builtinTlsSize at f4
  have hU : Memory.userLimit = 2 ^ 47 := rfl
  have hS : builtinTlsSize = 336 := rfl
  rw [hU] at lF lB lL lM
  rw [hS] at f4 lB
  have eB8 : (s.builtinTls + 8).toNat = s.builtinTls.toNat + 8 := by bv_omega
  have eT8 : (c.td s + 8).toNat = (c.td s).toNat + 8 := by bv_omega
  have eTZ : (c.td s - c.size s).toNat = (c.td s).toNat - (c.size s).toNat := by bv_omega
  have eP0 : (c.rsp - 32).toNat = (c.rsp - 80).toNat + 48 := by bv_omega
  have eP8 : (c.rsp - 32 - 8).toNat = (c.rsp - 80).toNat + 40 := by bv_omega
  have eP16 : (c.rsp - 32 - 16).toNat = (c.rsp - 80).toNat + 32 := by bv_omega
  have eP24 : (c.rsp - 32 - 24).toNat = (c.rsp - 80).toNat + 24 := by bv_omega
  have eP32 : (c.rsp - 32 - 32).toNat = (c.rsp - 80).toNat + 16 := by bv_omega
  have eP48 : c.rsp - 32 - 48 = c.rsp - 80 := by bv_omega
  have eL24 : (s.libc + 24).toNat = (s.libc + 16).toNat + 8 := by bv_omega
  have eL32 : (s.libc + 32).toNat = (s.libc + 16).toNat + 16 := by bv_omega
  have eL40 : (s.libc + 40).toNat = (s.libc + 16).toNat + 24 := by bv_omega
  have eM8 : (s.mainTls + 8).toNat = s.mainTls.toNat + 8 := by bv_omega
  have eM16 : (s.mainTls + 16).toNat = s.mainTls.toNat + 16 := by bv_omega
  have eM40 : (s.mainTls + 40).toNat = s.mainTls.toNat + 40 := by bv_omega
  have hP : cc.pushes = [(c.rsp - 32 - 8, 8), (c.rsp - 32 - 16, 8), (c.rsp - 32 - 24, 8),
      (c.rsp - 32 - 32, 8)] := by rw [CopyTlsCall.pushes, hrsp]
  have hSv : cc.saved = [c.rsp - 32 - 32, c.rsp - 32 - 24, c.rsp - 32 - 16, c.rsp - 32 - 8,
      c.rsp - 32] := by rw [CopyTlsCall.saved, hrsp]
  have hFi : cc.final s.libc = [(s.builtinTls, 8), (c.td s + 8, 8)] := by
    rw [CopyTlsCall.final, hblock, htd]
  have hLo : cc.loop s.libc = loopWrites (s.builtinTls + 8) (c.rsp - 80) (c.td s) (c.mods s) := by
    rw [CopyTlsCall.loop, hblock, hrsp, htd, eP48]
  have hmods : cc.mods = c.mods s := rfl
  have AP := @apart_in m _ hr hi hp
  have rd : ∀ {w : Range} {a : BitVec 64} {n : Nat}, w ∈ c.writes s → Within a n w → Readable m a n :=
    fun hw h => (hr _ hw).sub h.1 h.2
  have wr : ∀ {w : Range} {a : BitVec 64} {n : Nat}, w ∈ c.writes s → Within a n w →
      Writable code m a n := fun hw h => (hwr _ hw).sub h.1 h.2
  have nFL : (c.rsp - 80, 80) = (s.libc + 0x10, 0x20) → False := ne_snd (by decide)
  have nFM : (c.rsp - 80, 80) = (s.mainTls, 48) → False := ne_snd (by decide)
  have nFB : (c.rsp - 80, 80) = (s.builtinTls, builtinTlsSize) → False := ne_snd (by decide)
  have nLF : (s.libc + 0x10, 0x20) = (c.rsp - 80, 80) → False := ne_snd (by decide)
  have nLB : (s.libc + 0x10, 0x20) = (s.builtinTls, builtinTlsSize) → False := ne_snd (by decide)
  have nMF : (s.mainTls, 48) = (c.rsp - 80, 80) → False := ne_snd (by decide)
  have nMB : (s.mainTls, 48) = (s.builtinTls, builtinTlsSize) → False := ne_snd (by decide)
  have nBF : (s.builtinTls, builtinTlsSize) = (c.rsp - 80, 80) → False := ne_snd (by decide)
  have pushesOk : ∀ w ∈ cc.pushes, Writable code m w.1 8 ∧ Readable m w.1 8 := by
    rw [hP]
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨wr mF wi, rd mF wi⟩
  have libcOk : ∀ k ∈ ([16, 24, 32, 40] : List (BitVec 64)), Readable m (s.libc + k) 8 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact rd mL wi
  have pushesApart₀ : ApartAll m [s.libc + 16, s.libc + 24, s.libc + 32, s.libc + 40, c.rsp - 32]
      cc.pushes := by
    rw [hP]
    intro a ha w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first
        | exact AP mL mF wi wi (fun h => (nLF h).elim)
        | exact AP mF mF wi wi (fun _ => by (try dsimp only); omega)
  have savedApart : ApartAll m [cc.rsp - 8] [(cc.rsp - 16, 8), (cc.rsp - 24, 8), (cc.rsp - 32, 8)] ∧
      ApartAll m [cc.rsp - 16] [(cc.rsp - 24, 8), (cc.rsp - 32, 8)] ∧
      ApartAll m [cc.rsp - 24] [(cc.rsp - 32, 8)] := by
    rw [hrsp]
    refine ⟨?_, ?_, ?_⟩ <;> intro a ha w hw <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw <;> subst ha <;>
      rcases hw with rfl | rfl | rfl <;> exact AP mF mF wi wi (fun _ => by (try dsimp only); omega)
  have finalApart : ApartAll m cc.saved (cc.final s.libc) := by
    rw [hSv, hFi]
    intro a ha w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      exact AP mF mB wi wi (fun h => (nFB h).elim)
  have finalPair : Apart m cc.block 8 (cc.td s.libc + 8) 8 := by
    rw [hblock, htd]; exact AP mB mB wi wi (fun _ => by (try dsimp only); omega)
  have dtv : Writable code m cc.block 8 := by rw [hblock]; exact wr mB wi
  have dtvLink : Writable code m (cc.td s.libc + 8) 8 := by rw [htd]; exact wr mB wi
  have finalIn : ∀ w ∈ cc.pushes ++ cc.final s.libc,
      ((c.rsp - 80).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - 80).toNat + 48) ∨
      (s.builtinTls.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ s.builtinTls.toNat + builtinTlsSize) := by
    rw [hP, hFi]
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl)
    all_goals first | exact .inl ⟨by simp only; omega, by simp only; omega⟩
                    | exact .inr ⟨by simp only; omega, by simp only [hS]; omega⟩
  by_cases ht : (c.tls s).isSome
  · have hm1 : c.mods s = [⟨s.mainTls, c.image s, c.len s, c.size s⟩] := by
      simp [InitTlsCall.mods, ht]
    have mI : (c.image s, (c.len s).toNat) ∈ c.reads s := by simp [InitTlsCall.reads, ht]
    have hra : ∀ w ∈ c.writes s, Apart m (c.image s) (c.len s).toNat w.1 w.2 := fun w hw =>
      (ok.readsApart _ mI w hw).of_space hsp
    have IA : ∀ {w : Range} {b : BitVec 64} {k : Nat}, w ∈ c.writes s → Within b k w →
        Apart m (c.image s) (c.len s).toNat b k :=
      fun hw h => (hra _ hw).sub (hr _ hw).1 h.1 h.2
    have imgR : Readable m (c.image s) (c.len s).toNat := readable_of_space hsp (ok.image ht)
    have chainM : memLoad c.mem s.mainTls 64 = 0 := by
      simpa [ht] using ok.chain
    have hhead' : c.tlsHead s = s.mainTls := by simp [InitTlsCall.tlsHead, ht]
    have hLo' : cc.loop s.libc = [(s.builtinTls + 8, 8), (c.rsp - 80, 8),
        (c.td s - c.size s, (c.len s).toNat)] := by
      rw [hLo, hm1]; rfl
    refine ⟨⟨hdf, hwide, ok.codeLow, ?_, hlow, pushesOk, libcOk, ?_, ?_, dtv, dtvLink, ?_,
      savedApart, ?_, finalApart, finalPair⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hrsp]; exact rd mF wi
    ·
      rw [hmods, hm1, hhead]
      refine ⟨hhead', ok.mainTls, ?_, himage, hlen, hoff, ?_⟩
      · intro a ha
        simp only [TlsModule.fields, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact rd mM wi
      · show memLoad m s.mainTls 64 = 0
        rw [hlink, chainM]
    ·
      rw [hmods, hm1, hblock, hrsp, htd, eP48]
      exact ⟨wr mB wi, wr mF wi, rd mF wi, imgR, wr mB wi, IA mB wi,
        AP mF mB wi wi (fun h => (nFB h).elim), trivial⟩
    ·
      intro a ha w hw
      rw [hmods, hm1] at ha
      simp only [fieldsOf, TlsModule.fields, List.append_nil, List.mem_append] at ha
      rcases ha with ha | ha
      · exact pushesApart₀ a (by rw [hrsp] at ha; exact ha) w hw
      · rw [hP] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hw
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          exact AP mM mF wi wi (fun h => (nMF h).elim)
    ·
      rw [hLo', hSv, hmods, hm1]
      intro a ha w hw
      simp only [fieldsOf, TlsModule.fields, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha hw
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;>
        first
          | exact AP mL mB wi wi (fun h => (nLB h).elim)
          | exact AP mL mF wi wi (fun h => (nLF h).elim)
          | exact AP mF mB wi wi (fun h => (nFB h).elim)
          | exact AP mF mF wi wi (fun _ => by (try dsimp only); omega)
          | exact AP mM mB wi wi (fun h => (nMB h).elim)
          | exact AP mM mF wi wi (fun h => (nMF h).elim)
    ·
      rw [hblock, htd, hmods, hm1, hFi,
        show copyTargets (s.builtinTls + 8) (c.td s) [⟨s.mainTls, c.image s, c.len s, c.size s⟩] ++
          [(s.builtinTls, 8), (c.td s + 8, 8)] = [(s.builtinTls + 8, 8),
          (c.td s - c.size s, (c.len s).toNat), (s.builtinTls, 8), (c.td s + 8, 8)] from rfl]
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))) <;> intro w hw <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
        rcases hw with rfl | rfl | rfl <;>
        exact AP mB mB wi wi (fun _ => by (try dsimp only); omega)
    ·
      rw [hmods, hm1, htd]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact injective_sub (hi _ mB) wi
    ·
      rw [hmods, hm1, hP, hblock, htd, hFi, hrsp, eP48]
      intro p hp w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [copyTargets, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact IA mF wi | exact IA mB wi
    ·
      rw [hmods, hm1, hblock, htd, hrsp, eP48]
      intro w hw
      simp only [copyTargets, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact AP mB mF wi wi (fun h => (nBF h).elim)
    ·
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact finalIn w (List.mem_append_left _ hw)
      · rw [hLo'] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact .inr ⟨by simp only; omega, by simp only [hS]; omega⟩
        · exact .inl ⟨by simp only; omega, by simp only; omega⟩
        · exact .inr ⟨by simp only; omega, by simp only [hS]; omega⟩
      · exact finalIn w (List.mem_append_right _ hw)
  · have hm0 : c.mods s = [] := by simp [InitTlsCall.mods, ht]
    have chainL : memLoad c.mem (s.libc + 16) 64 = 0 := by
      simpa [ht] using ok.chain
    have hhead' : c.tlsHead s = memLoad c.mem (s.libc + 16) 64 := by simp [InitTlsCall.tlsHead, ht]
    have hLo0 : cc.loop s.libc = [] := by rw [hLo, hm0]; rfl
    refine ⟨⟨hdf, hwide, ok.codeLow, ?_, hlow, pushesOk, libcOk, ?_, ?_, dtv, dtvLink, ?_,
      savedApart, ?_, finalApart, finalPair⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hrsp]; exact rd mF wi
    · rw [hmods, hm0, hhead, hhead', chainL]; rfl
    · rw [hmods, hm0]; trivial
    · intro a ha w hw
      rw [hmods, hm0] at ha
      simp only [fieldsOf, List.append_nil] at ha
      exact pushesApart₀ a (by rw [hrsp] at ha; exact ha) w hw
    · rw [hLo0]; intro a _ w hw; simp at hw
    · rw [hblock, htd, hmods, hm0, hFi, show copyTargets (s.builtinTls + 8) (c.td s) [] ++
        [(s.builtinTls, 8), (c.td s + 8, 8)] = [(s.builtinTls, 8), (c.td s + 8, 8)] from rfl]
      refine .cons ?_ (.cons ?_ .nil) <;> intro w hw <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
        subst hw <;> exact AP mB mB wi wi (fun _ => by (try dsimp only); omega)
    · rw [hmods, hm0]; intro p hp; simp at hp
    · rw [hmods, hm0]; intro p hp; simp at hp
    · rw [hmods, hm0]; intro w hw; simp [copyTargets] at hw
    · intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact finalIn w (List.mem_append_left _ hw)
      · rw [hLo0] at hw; simp at hw
      · exact finalIn w (List.mem_append_right _ hw)

end LinuxUserProofs.Musl.InitTls
