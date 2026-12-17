module
public import BHPT.AtomDecompYclaim

@[expose] public section

/-! Sum the literal site array over its actual original anchor
contacts, not an abstract process of unspecified attainability.
Weights can vary with every written coordinate of a test. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble Coins
variable {g K N v t e : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L M : Fin g→Nat} {z C : Rat}

namespace Lens

theorem one_site {α : Type} (V : List α) (nd : V.Nodup) {a : α} (ha : a∈V)
    (f : α→Rat) [DecidableEq α] :
    (V.map (fun t => if t=a then f t else 0)).sum=f a := by
  have q : (V.filter (fun t => decide (t=a))).Perm [a] :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr (by
      intro t
      simp only [List.mem_filter,List.mem_singleton,decide_eq_true_eq]
      exact ⟨And.right,fun e => ⟨e.symm ▸ ha,e⟩⟩)
  have h := rat_sum_perm q f
  rw [sum_filter_as_ite,List.map_singleton,List.sum_singleton] at h
  simpa only [decide_eq_true_eq] using h

theorem regroup (q : Lens g) (U : AtomDecomposition F K) (b : Scaffold.Coefficient F v)
    (label : (i : Fin g)→Fin (F i).order→Fin v) :
    ((List.finRange g).map fun i =>
      ((U i).anchors.map fun a => q.observe b i a (label i a)).sum).sum=
    (q.places.map fun i => ((U i).anchors.map fun a => b i a (label i a)).sum).sum := by
  cases q with
  | grouped => rfl
  | guest i =>
    let f (t : Fin g) := ((U t).anchors.map fun a => b t a (label t a)).sum
    rw [places,List.map_singleton,List.sum_singleton]
    change _=f i
    rw [←one_site _ (List.nodup_finRange g) (List.mem_finRange i) f]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    by_cases h : j=i
    · subst j; simp [observe,oneTest,f]
    · simp [observe,oneTest,h,rat_sum_const,Rat.mul_zero]

end Lens

namespace Expansion
variable (R : D.Expansion) (origin : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (edge : Edge v→Bool)

abbrev Both := (i : Fin g)→Face→R.SiteArray origin s edge i

noncomputable def invoice (q : Lens g) (f : R.Both origin s edge) :
    Scaffold.Coefficient F v :=
  q.observe (R.bothSides origin s edge q.path f)

noncomputable def register (q : Lens g) (f : R.Both origin s edge)
    (ready : U.Ready M t N e z C) (paid : D.Costed t N L) (crop : D.Recrop U)
    (lim : ∀ i u,R.Priced origin s edge i u q.path (f i u) (C/(q.spread N:Rat))) :
    U.Commission N e z (R.invoice origin s edge q f) :=
  ready.quote q _ (R.priced_sides origin s edge q.path f paid crop _
    (ratio_nonneg ready.nonneg (ready.denominator q)) lim)

end Expansion
end BHPT.AtomPrep.AtomDecomposition
