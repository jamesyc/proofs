module
public import BHPT.AtomDecompAXactual

@[expose] public section

/-! The same regrouping carries the true ideal marginal at every
source. In particular one job's first marginal is measured at each
of its own reverse-ordered positions, never at a free pin. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    (q : D.LeafID→Fin v→Rat)

def testMean {d : Nat} (μ f : Fin d→Rat) :=
  ((List.finRange d).map fun y => μ y*f y/(d:Rat)).sum

noncomputable def goal :=
  ((List.finRange D.idList.length).map fun u => testMean (J.plan.law u).first (q u)).sum

noncomputable def pinGoal :=
  (A.hub.attach.map fun h => ((List.finRange h.val.pins).map
    fun j => testMean (J.book.pin.O h.val.site) (J.route.pinPart q h j)).sum).sum

noncomputable def atomGoal :=
  ((List.finRange D.jobs.length).map fun a => ((List.finRange _).map
    fun x => testMean (J.seat.profile a x).first (J.route.atomPart R q a x)).sum).sum

theorem right_profile (a) (x : SortedIndex R a) :
    J.measure (sortedPayer R A a x)=(J.seat.profile a x).first := by
  rw [sortedPayer,measure,(R.origin a).up_down]

theorem estimates :
    J.goal q=J.pinGoal q+J.atomGoal q := by
  rw [goal,J.route.sent_sum R J.sound]
  let f := fun s => testMean (J.measure s) (J.route.weight q s)
  have eq (s) : J.route.sent (fun u => testMean (J.plan.law u).first (q u)) s=f s := by
    unfold f Routing.weight Routing.sent
    by_cases k : ∃ u,J.route.owner u=s
    · simp only [dite_eq_left k,J.stem_profile,Classical.choose_spec k]
    · simp [k,testMean,rat_sum_const,Rat.div_def]
  rw [funext eq,upstream_sum]
  simp only [f,J.right_profile]
  rfl

end BHPT.AtomPrep.AtomDecomposition.TipBook
