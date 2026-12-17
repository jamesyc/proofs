module
public import BHPT.PathChestBeforeDE

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

/-- Data known without installing either the D or E atoms.
Rows of D, rows of E and rows retained for F use disjoint guests,
including after the active-label projection. -/
structure Bindings (I : Earlier A G) (D : DBook A L G j q)
    {P : PaidOrdinaryAtoms D.roster.templates} (E : EBook A (D.afterGraph P) t)
    (V : LongRows J A) : Prop where
  cover : ∀ a : CropAddress C, I.early a ∨ (∃ i z, a = pairedAddr D i z) ∨
    (∃ i, a = E.origin i) ∨ ∃ i, a = V.addr i
  shortLong : ∀ i z, D.guest i ≠ V.owner z
  shortSeven : ∀ i z, D.guest i ≠ (E.origin z).1
  longSeven : ∀ i z, V.owner i ≠ (E.origin z).1
  closedD : ∀ (a : CropAddress C) ha i x, a.1 = D.guest i →
    (I.run a ha).interior x → D.before i x = false
  closedE : ∀ (a : CropAddress C) ha x, (I.run a ha).interior x → E.free a.1 x = false
  closedF : ∀ (a : CropAddress C) ha i x, a.1 = V.owner i →
    (I.run a ha).interior x → J.free i x = false

/-- The exact correspondence before F. -/
def planned (D : DBook A L G j q) (V : LongRows J A)
    (a : CropAddress C) : KeyE b j n → Prop
  | .inl p => ∃ z, a = pairedAddr D p.1 z ∧ p.2 = D.idx p.1 z
  | .inr i => a = V.addr i


variable {I : Earlier A G} {V : LongRows J A}

theorem planned_unique {a c : CropAddress C} {u}
    (h : planned D V a u) (k : planned D V c u) : a=c := by
  cases u
  · obtain ⟨w,rfl,r⟩ := h
    obtain ⟨z,rfl,s⟩ := k
    rw [D.idx_inj _ (r.symm.trans s)]
  · exact Eq.trans h (Eq.symm k)

theorem planned_same (s : Bindings I D E V) {a c : CropAddress C} {u w}
    (same : a.1=c.1) (h : planned D V a u) (k : planned D V c w) :
    ownerE J u = ownerE J w := by
  cases u with
  | inl i =>
    obtain ⟨z,rfl,_⟩ := h
    cases w with
    | inl l =>
      obtain ⟨p,rfl,_⟩ := k
      exact congrArg Sum.inl (D.guestInj same)
    | inr l =>
      change c = V.addr l at k
      exact False.elim (s.shortLong i.1 _ (same.trans ((congrArg Sigma.fst k).trans (V.guest l))))
  | inr i =>
    change a = V.addr i at h
    subst a
    cases w with
    | inl l =>
      obtain ⟨p,rfl,_⟩ := k
      exact False.elim (s.shortLong l.1 _ (same.symm.trans (V.guest i)))
    | inr l =>
      change c = V.addr l at k
      subst c
      rw [V.guest i,V.guest l] at same
      exact congrArg Sum.inr (V.inj same)

end BHPT.PathCase.StageG
