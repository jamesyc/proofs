module
public import BHPT.AtomDecompXcharge

@[expose] public section

/-! Earlier direct and later secondary exclusions have distinct
geometry. In a signed loss overlapping exclusions must not be
charged twice. Give priority to the earlier-neighbor test. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Nibble
variable {g K w N v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)
    (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)

noncomputable def prior (a : Fin D.jobs.length) :=
  R.contact label (D.job a).1 .primary [.direct] a

noncomputable def following (a : Fin D.jobs.length) :=
  R.contact label (D.job a).1 .secondary [] a

theorem mem_prior (a y) : y∈R.prior label a ↔
    ∃ p,R.Primary a p ∧ ∃ r∈(D (D.job a).1).direct p,label (D.job a).1 r=y := by
  rw [prior,contact,List.mem_map]
  constructor
  · rintro ⟨r,m,eq⟩
    obtain ⟨p,h,k⟩ := (R.roster_one ..).mp m
    exact ⟨p,(R.primary_iff ..).mp h,r,k,eq⟩
  · rintro ⟨p,h,r,t,eq⟩
    exact ⟨r,(R.roster_one ..).mpr ⟨p,(R.primary_iff ..).mpr h,t⟩,eq⟩

theorem mem_following (a : Fin D.jobs.length) (y : Fin v) :
    y∈R.following label a ↔
    ∃ j : Fin (R.table label s e a).fixed,j.val≠(R.rooted label s e a).primary ∧
      (R.table label s e a).anchor j=y := by
  rw [following,contact,R.roster_here,List.mem_map]
  constructor
  · rintro ⟨z,t,eq⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((R.secondary_iff ..).mp t).1
    exact ⟨j,(R.secondary_get a j).mp t,eq⟩
  · rintro ⟨j,ne,eq⟩
    exact ⟨_,(R.secondary_get a j).mpr ne,eq⟩

noncomputable def veto (m n : R.CheckAt label s e) : R.Events label s e :=
  fun a x => (R.prior label a).any (m a x) || (R.following label a).any (n a x)

noncomputable def skip (m : R.CheckAt label s e) (f : R.Values label s e) :
    R.Values label s e :=
  fun a x => if (R.prior label a).any (m a x) then 0 else f a x

theorem skip_limit (m : R.CheckAt label s e) {f C} (h : R.Limited label s e f C) :
    R.Limited label s e (R.skip label s e m f) C := by
  intro a x
  have high := (h a x).2
  have low := (h a x).1
  unfold skip
  split
  · exact ⟨by grind,by grind⟩
  · exact h a x

theorem both_entry (B : D.Costed w N L) (i : Fin g)
    (m n : R.CheckAt label s e) (f : R.Values label s e) :
    R.erased label s e i (R.veto label s e m n) f=
      R.entry label s e i .primary [.direct] m f+
      R.entry label s e i .secondary [] n (R.skip label s e m f) := by
  rw [R.entry_exact label s e B,R.entry_exact label s e B,erased,erased,erased,
    ←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a h
  have hi : (D.job a).1=i := (show D.here i a from Decomp.mem_vertices.mp h)
  subst i
  rw [AtomTemplate.siteSum,AtomTemplate.siteSum,AtomTemplate.siteSum,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [veto,skip,prior,following,affected]
  have eq (t u : Bool) (d : Rat) :
      (if t||u then d else 0)=(if t then d else 0)+
        (if u then (if t then 0 else d) else 0) := by
    cases t <;> cases u <;> simp <;> grind
  exact eq _ _ _

end BHPT.AtomPrep.AtomDecomposition.Expansion
