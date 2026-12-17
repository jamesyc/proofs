module
public import BHPT.AtomDecompAEattach

@[expose] public section

/-! Assign the free-pin transition type to its actual source hub.
An owner is found by the immutable roster, not by inverting a late
host label. Uniqueness follows from both the primary port and the
no-duplicate pin roster. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge Decomp
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) (A : U.Scaffold v)

def Held (a : Fin D.jobs.length) (h : A.HostHub) : Prop :=
  ∃ j : Fin h.val.pins, (A.pinSite h j).1=(D.job a).1 ∧
    (A.pinSite h j).2∈R.roster (A.pinSite h j).1 .primary [] a

theorem holds {i} {a} {z : Fin (F i).order}
    (guest : (D.job a).1=i) {h j} (owner : A.pinSite h j=⟨i,z⟩)
    (has : z∈R.roster i .primary [] a) : R.Held A a h := by
  refine ⟨j,?_⟩
  rw [owner]
  exact ⟨guest.symm,has⟩

theorem held_unique {a h h'} (u : R.Held A a h) (t : R.Held A a h') : h=h' := by
  obtain ⟨j,g,p⟩ := u
  obtain ⟨k,b,q⟩ := t
  suffices w : ∀ x y : FamilyAnchorSite F,x.1=(D.job a).1 → y.1=(D.job a).1 →
      x.2∈R.roster x.1 .primary [] a → y.2∈R.roster y.1 .primary [] a → x=y from
    (A.pin_site_unique (w _ _ g b p q)).1
  rintro ⟨i,s⟩ ⟨u,r⟩ h₁ h₂
  change i=_ at h₁
  change u=_ at h₂
  subst i u
  intro m n
  have unique : ∀ x∈R.roster (D.job a).1 .primary [] a,
      ∀ y∈R.roster (D.job a).1 .primary [] a,x=y := by
    intro x l y k
    rw [R.roster_here,R.primary_iff] at l k
    obtain ⟨_,rfl⟩ := l
    obtain ⟨_,rfl⟩ := k
    rfl
  exact congrArg (Sigma.mk _) (unique s m r n)

open scoped Classical in
noncomputable def pinType (a : Fin D.jobs.length) : Option (Fin v) :=
  if e : ∃ h,R.Held A a h then some (Classical.choose e).val.site else none

theorem has_type {a h} (q : R.Held A a h) :
    R.pinType A a=some h.val.site := by
  have u : ∃ h,R.Held A a h := ⟨h,q⟩
  rw [pinType,dite_eq_left u,R.held_unique A (Classical.choose_spec u) q]

theorem none_type {a} (q : ∀ h,¬R.Held A a h) : R.pinType A a=none :=
  dite_eq_right (fun e => Exists.elim e q)

theorem type_at {i} {a} {z : Fin (F i).order} (m : a∈D.atGuest i)
    {h j} (owner : A.pinSite h j=⟨i,z⟩)
    (has : z∈R.roster i .primary [] a) :
    R.pinType A a=some h.val.site :=
  R.has_type A (R.holds A ((mem_vertices (P:=D.here i)).mp m) owner has)

end BHPT.AtomPrep.AtomDecomposition.Expansion
