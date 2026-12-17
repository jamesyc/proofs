module
public import BHPT.PathCaseAPrimaryIdeal

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble PinMerge

namespace EdgeLaw
variable {v : Nat}

theorem marginals_le_joint_cap (J : EdgeLaw v) (C : Rat)
    (high : ∀ x y,J.joint (x,y)≤C) (z : Fin v) :
    J.first z≤C ∧ J.second z≤C := by
  have p := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt)
  constructor
  · apply Rat.le_of_mul_le_mul_left _ p
    rw [←J.row_sum z]
    simpa [rat_sum_const] using rat_sum_map_le (List.finRange v)
      (fun y=>J.joint (z,y)) (fun _=>C) (fun y _=>high z y)
  · apply Rat.le_of_mul_le_mul_left _ p
    rw [←J.col_sum z]
    simpa [rat_sum_const] using rat_sum_map_le (List.finRange v)
      (fun x=>J.joint (x,z)) (fun _=>C) (fun x _=>high x z)

end EdgeLaw

end BHPT.AtomPrep

namespace BHPT.AtomPrep.PinMerge.PathJointBook
open Coins Nibble
open PathCase.PTilt
variable {v g n A : Nat} {H : List (HubPlacement v g)} {δ M : Rat} {V : LoadProfile v}
    {B : RosterJointBook H n A δ M V} {I : Input v} (Q : PathJointBook B I)

theorem path_cutlaw_joint_cap (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (s : Option (Fin v)) (x y : Fin v) :
    (Q.cutLaw I.positive δ0 δ1 M1 s).joint (x,y)≤(M+δ/2)/(δ/2) := by
  unfold cutLaw
  split
  · change (Q.law s).joint (x,y)≤_
    have u := (Q.bounds s x y).2
    apply Rat.le_of_mul_le_mul_right _ δ0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt δ0)]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt δ0))
      (by have h := Rat.mul_le_mul_of_nonneg_left δ1 (by grind : 0≤M+δ/2);simpa using h)
  let T := Q.law s
  let F := B.allowed s
  have bound := T.filled_bounds F (δ/2) (M+δ/2) δ1 M1
    (fun x y hx hy=>⟨Q.entries s x y hx hy,(Q.bounds s x y).2⟩)
  have norm := (T.fill_marginal_bounds F I.positive (δ/2) (M+δ/2) bound).2.2
  have hp : 0<T.fillMean F := by have q := norm.1; grind only
  change (T.fillMean F)⁻¹*T.fill F x y≤_
  apply Rat.le_of_mul_le_mul_right _ hp
  have assoc : ∀ a b c : Rat,(a*b)*c=(a*c)*b := fun a b c=>by grind only
  rw [assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt hp),Rat.one_mul]
  have m := Rat.mul_le_mul_of_nonneg_left norm.1
    (Rat.mul_nonneg (by grind : 0≤M+δ/2) (Rat.le_of_lt (Rat.inv_pos.mpr δ0)))
  change (M+δ/2)/(δ/2)*(δ/2)≤_ at m
  rw [Rat.div_mul_cancel (Rat.ne_of_gt δ0)] at m
  exact Rat.le_trans (bound x y).2 m

theorem path_cutlaw_oriented_cap (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (s : Option (Fin v)) (b : Bool) (z : Fin v) :
    ((Q.cutLaw I.positive δ0 δ1 M1 s).orient b).first z≤(M+δ/2)/(δ/2) := by
  have h := EdgeLaw.marginals_le_joint_cap (Q.cutLaw I.positive δ0 δ1 M1 s) _
    (Q.path_cutlaw_joint_cap δ0 δ1 M1 s) z
  cases b
  · exact h.2
  · exact h.1

end BHPT.AtomPrep.PinMerge.PathJointBook
