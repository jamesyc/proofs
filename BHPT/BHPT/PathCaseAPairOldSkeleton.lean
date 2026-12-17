module
public import BHPT.PathCaseAPairPrepaid
public import BHPT.EdgeSkeleton

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble
variable {v g K l w : Nat} {F : Family g} {W : Batch F} (S : Program W K w l v)
    (X : S.D.Scaffold v)

/-- Charges the ordinary physical pair's two old skeleton
orientations from the literal P scaffold weighted history. -/
theorem path_skeleton_pair_fee (l0 : 1≤l) (v0 : 0<v)
    (weight : ∀ y,(X.oldPaid (fun i x=>K*(W.family i).graph.degree x) [y]:Rat)≤
      (7/(w:Rat))*(v:Rat)+1)
    {b c : SourceFare W.family} {a : Rat} (a0 : 0≤a) (f : Edge v)
    (bb : Scaffold.Under b (S.D.tariff []) a) (cc : Scaffold.Under c (S.D.tariff []) a) :
    X.skelScore (Scaffold.tipPair f b c)≤skeletonFee v w a := by
  have term (y : Fin v) : X.oldPaid (S.D.tariff []) [y]≤
      5*X.oldPaid (fun i x=>K*(W.family i).graph.degree x) [y] := by
    unfold Scaffold.oldPaid
    have h := SmallCore.mass_scale 5 (fun q : FamilyAnchorSite W.family=>
      if X.label q.1 q.2∈[y] then sitePrice (fun i x=>K*(W.family i).graph.degree x) q else 0)
      (L:=S.D.nonhubSites)
    unfold SmallCore.mass at h
    rw [←h]
    apply DegreeLedger.sum_map_le
    intro x _
    split
    · rw [sitePrice,sitePrice,tariff,fixed_here (S.uncut_costed l0)]
      rw [←Nat.mul_assoc]
      exact S.D.source_degree (S.uncut_costed l0) x.1 x.2
    · rw [Nat.mul_zero]
      exact Nat.le_refl _
  have one (y : Fin v) : (X.oldPaid (S.D.tariff []) [y]:Rat)≤
      5*(7/(w:Rat)*(v:Rat)+1) := by
    have h := Rat.natCast_le_natCast.mpr (term y)
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (weight y) (by decide))
  have bound := Rat.mul_le_mul_of_nonneg_left (rat_add_le (one f.high) (one f.low))
    (ratio_nonneg a0 v0)
  unfold Scaffold.oldPaid at bound
  rw [cast_sum_nat,cast_sum_nat,List.map_map,List.map_map,←rat_sum_map_add,←rat_sum_map_scale] at bound
  apply Rat.le_trans _ (Rat.le_trans bound (by unfold skeletonFee;grind))
  apply rat_sum_map_le
  intro q _
  simpa only [Function.comp_def,sitePrice,List.mem_singleton] using
    (Scaffold.tip_pair_cover f v0 bb cc q.1 q.2 (X.label q.1 q.2)).2

end BHPT.AtomPrep.Parity.Program
