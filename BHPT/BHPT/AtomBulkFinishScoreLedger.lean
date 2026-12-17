module
public import BHPT.AtomBulkFinishScoreRecord

@[expose] public section

/-! # Each selected tuple contributes exactly its assigned weights -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern Decomp AtomDecomposition
variable {v g c j K : Nat} {S : Fin j→AtomTemplate v g}
    {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

theorem stripe_exact (L : Stripe v g) (q : ScoreTable S) (support : L.holds q)
    (a : Fin j) (x : Fin (S a).free) (y : Fin v) :
    (L.sites.map fun z =>
      if (S a).guest=z.1 ∧ y=z.2 then q a x z.2 else 0).sum=q a x y := by
  by_cases zero : q a x y=0
  · rw [zero]
    have f : (fun z : Fin g × Fin v =>
        if (S a).guest=z.1 ∧ y=z.2 then q a x z.2 else 0)=(fun _ => 0) := by
      funext z
      split
      · rename_i h
        rw [←h.2,zero]
      rfl
    rw [f,rat_sum_const,Rat.mul_zero]
  apply Eq.trans _ (Lens.one_site _ L.distinct (support a x y zero)
    (fun z => q a x z.2))
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  exact ite_congr (propext ⟨fun h => Prod.ext h.1.symm h.2.symm,fun h => h ▸ ⟨rfl,rfl⟩⟩)
    (fun _ => rfl) (fun _ => rfl)

theorem scored_entry (L : Stripe v g) (q : ScoreTable S) (t : AtomChoice S) :
    (scored L q).perTuple t=(L.sites.map fun z => scoreEntry q z t).sum := by
  rw [scored,BulkWatch.indexBy_perTuple]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  split
  · rfl
  next h =>
    have off (x : Fin (S t.1).free) : ¬((S t.1).guest=z.1 ∧ t.2.atFree x=z.2) :=
      fun k => h ((t.2.exact_guest_slot t.1 z.1 z.2).mpr
        ⟨k.1,List.mem_map.mpr ⟨x,List.mem_finRange _,k.2⟩⟩)
    simp only [scoreEntry,off,ite_false,rat_sum_const,Rat.mul_zero]

theorem scored_tuple (L : Stripe v g) (q : ScoreTable S) (support : L.holds q)
    (t : AtomChoice S) :
    (scored L q).perTuple t=
      ((List.finRange (S t.1).free).map fun x => q t.1 x (t.2.atFree x)).sum := by
  rw [scored_entry]
  unfold scoreEntry
  rw [rat_sum_map_swap]
  exact congrArg List.sum (List.map_congr_left fun x _ =>
    stripe_exact L q support t.1 x (t.2.atFree x))

noncomputable def collected (q : ScoreTable S) (P : PaidOrdinaryAtoms S) :=
  ((List.finRange j).map fun a =>
    ((List.finRange (S a).free).map fun x => q a x ((P.pick a).atFree x)).sum).sum

theorem scored_collected (L : Stripe v g) (q : ScoreTable S) (support : L.holds q)
    (P : PaidOrdinaryAtoms S) : (scored L q).cost P.choices=collected q P := by
  unfold BulkWatch.cost collected
  rw [←rat_sum_perm P.allJobs,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,T⟩ m
  rw [scored_tuple L q support]
  dsimp only [Function.comp_def]
  rw [P.pick_eq a T m]

end BHPT.AtomPrep.PinMerge
