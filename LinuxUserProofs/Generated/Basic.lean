import X86.Machine.Step

namespace LinuxUserProofs.Generated

open X86 X86.Runtime

variable {σ : Type}

def norm (s : X86.State σ) : X86.State Unit :=
  { s with external := (), Next_IP := 0, CR2 := 0
           Double_Fault_Contributory_Exception := 0
           «Random_Numbers::HW_NRND_GEN» := default
           diagnostics := ""
           traceEventsRev := []
           Concurrent_Exception := { s.Concurrent_Exception with vector := 0 } }

def merge (p : X86.State Unit) (e : σ) : X86.State σ := { p with external := e }

def mergeN (p : X86.State Unit) (n : BitVec 64) (e : σ) : X86.State σ :=
  { p with external := e, Next_IP := n }

def mergeC (p : X86.State Unit) (c : BitVec 64) (e : σ) : X86.State σ :=
  { p with external := e, CR2 := c }

def mergeNC (p : X86.State Unit) (n c : BitVec 64) (e : σ) : X86.State σ :=
  { p with external := e, Next_IP := n, CR2 := c }

structure Flags where
  nip : Bool
  cr2 : Bool
  user : Bool
  deriving DecidableEq

namespace Flags

def none : Flags := ⟨false, false, false⟩

def le (r F : Flags) : Prop :=
  (r.nip = true → F.nip = true) ∧ (r.cr2 = true → F.cr2 = true) ∧ (r.user = true → F.user = true)

def leb (r F : Flags) : Bool := (!r.nip || F.nip) && (!r.cr2 || F.cr2) && (!r.user || F.user)

def union (F t : Flags) : Flags := ⟨F.nip || t.nip, F.cr2 || t.cr2, F.user && !t.user⟩

def seq (s t : Flags) : Flags := ⟨s.nip || t.nip, s.cr2 || t.cr2, s.user || t.user⟩

def join (s t : Flags) : Flags := ⟨s.nip && t.nip, s.cr2 && t.cr2, s.user || t.user⟩

def err (F : Flags) : Flags := ⟨F.nip, F.cr2, false⟩

def weakerb (t' t : Flags) : Bool := (!t'.nip || t.nip) && (!t'.cr2 || t.cr2) && (!t.user || t'.user)

theorem le_of_leb {r F : Flags} (h : leb r F = true) : le r F := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨d, e, f⟩ := F
  simp only [leb, le] at *
  revert a b c d e f h
  decide

theorem none_le (F : Flags) : le Flags.none F :=
  ⟨fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h)⟩

theorem le_refl (F : Flags) : le F F := ⟨id, id, id⟩

theorem le_trans {a b c : Flags} (ab : le a b) (bc : le b c) : le a c :=
  ⟨fun h => bc.1 (ab.1 h), fun h => bc.2.1 (ab.2.1 h), fun h => bc.2.2 (ab.2.2 h)⟩

theorem err_le (F : Flags) : le F.err F := ⟨id, id, fun h => (nomatch h)⟩

theorem err_le_union (F t : Flags) : le F.err (F.union t) := by
  obtain ⟨a, b, c⟩ := F
  obtain ⟨d, e, f⟩ := t
  simp only [le, err, union]
  refine ⟨?_, ?_, fun h => (nomatch h)⟩
  · revert a d; decide
  · revert b e; decide

theorem union_seq (F s t : Flags) : (F.union s).union t = F.union (s.seq t) := by
  obtain ⟨a, b, c⟩ := F
  obtain ⟨d, e, f⟩ := s
  obtain ⟨g, h, i⟩ := t
  simp only [union, seq, mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · revert a d g; decide
  · revert b e h; decide
  · revert c f i; decide

theorem union_none (F : Flags) : F.union Flags.none = F := by
  obtain ⟨a, b, c⟩ := F
  simp only [union, none, Bool.or_false, Bool.not_false, Bool.and_true]

theorem union_mono {F G s t : Flags} (fg : le F G) (st : weakerb s t = true) :
    le (F.union s) (G.union t) := by
  obtain ⟨a, b, c⟩ := F
  obtain ⟨d, e, f⟩ := G
  obtain ⟨g, h, i⟩ := s
  obtain ⟨j, k, l⟩ := t
  obtain ⟨h1, h2, h3⟩ := fg
  simp only [le, union, weakerb, Bool.and_eq_true] at *
  obtain ⟨⟨s1, s2⟩, s3⟩ := st
  refine ⟨?_, ?_, ?_⟩
  · revert a d g j h1 s1; decide
  · revert b e h k h2 s2; decide
  · revert c f i l h3 s3; decide

theorem join_weaker_left (s t : Flags) : weakerb (s.join t) s = true := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨d, e, f⟩ := t
  revert a b c d e f; decide

theorem join_weaker_right (s t : Flags) : weakerb (s.join t) t = true := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨d, e, f⟩ := t
  revert a b c d e f; decide

theorem weakerb_refl (t : Flags) : weakerb t t = true := by
  obtain ⟨a, b, c⟩ := t; revert a b c; decide

end Flags

structure Rel (E : σ → σ → Prop) (F : Flags) (a b : X86.State σ) : Prop where
  view : norm a = norm b
  ext : E a.external b.external
  nip : F.nip = true → a.Next_IP = b.Next_IP
  cr2 : F.cr2 = true → a.CR2 = b.CR2
  ce : a.Concurrent_Exception.valid = true → a.Concurrent_Exception.vector = b.Concurrent_Exception.vector
  user : F.user = true → a.CPL = 3 ∧ a.Current_Event = .No_Event

theorem Rel.mono {E : σ → σ → Prop} {F G : Flags} {a b : X86.State σ} (h : Rel E F a b)
    (le : Flags.le G F) : Rel E G a b :=
  ⟨h.view, h.ext, fun g => h.nip (le.1 g), fun g => h.cr2 (le.2.1 g), h.ce, fun g => h.user (le.2.2 g)⟩

def okF {ε α : Type} (r : Except ε α) (G F : Flags) : Flags :=
  match r with
  | .ok _ => G
  | .error _ => F

theorem okF_le {ε α : Type} (r : Except ε α) {G G' F F' : Flags} (hg : Flags.le G G')
    (hf : Flags.le F F') : Flags.le (okF r G F) (okF r G' F') := by
  cases r
  · exact hf
  · exact hg

def SRel {ε α : Type} (E : σ → σ → Prop) (r t : Flags)
    (x : SpecM ε (X86.State σ) α) : Prop :=
  ∀ (F : Flags) (a b : X86.State σ), Flags.le r F → Rel E F a b →
    (x a).1 = (x b).1 ∧ Rel E (okF (x a).1 (F.union t) F.err) (x a).2 (x b).2

def POut {ε α : Type} (E : σ → σ → Prop) (G F : Flags) :
    Option (Except (Error ε) α × X86.State σ) → Option (Except (Error ε) α × X86.State σ) → Prop
  | none, none => True
  | some p, some q => p.1 = q.1 ∧ Rel E (okF p.1 G F) p.2 q.2
  | _, _ => False

def PRel {ε α : Type} (E : σ → σ → Prop) (r t : Flags)
    (x : PartialSpecM ε (X86.State σ) α) : Prop :=
  ∀ (F : Flags) (a b : X86.State σ), Flags.le r F → Rel E F a b →
    POut E (F.union t) F.err (x a) (x b)

theorem POut.mono {ε α : Type} {E : σ → σ → Prop} {G F G' F' : Flags}
    {u v : Option (Except (Error ε) α × X86.State σ)} (h : POut E G F u v) (hg : Flags.le G' G)
    (hf : Flags.le F' F) : POut E G' F' u v := by
  cases u with
  | none => cases v with
    | none => trivial
    | some => exact h.elim
  | some p => cases v with
    | none => exact h.elim
    | some q => exact ⟨h.1, h.2.mono (okF_le _ hg hf)⟩

end LinuxUserProofs.Generated
