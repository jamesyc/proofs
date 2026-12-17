module
public import BHPT.AtomRosterJointRanges

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble TerminalMoments
variable {v : Nat}

def SignedJointLaw.fillError (good : Fin v→Bool) (M : Rat) : Rat :=
  (anchorReject good:Rat)*(1+M)/(v:Rat)

private theorem box_zero_of_pos {M : Rat} (M0 : 0≤M) : Box 0 M := ⟨by grind,M0⟩

private theorem average_defect (g : Fin v→Rat) (good : Fin v→Bool) (M : Rat)
    (_M0 : 0≤M) (v0 : 0<v) (raw : ∀ y,Box (g y) M) :
    Box (anchorSum (anchorNum (fun y => 1-g y) (fun y => !good y))/(v:Rat)) (SignedJointLaw.fillError good M) := by
  let N := (v:Rat)
  have one y (_ : y ∈ (List.finRange v).filter (fun z => !good z)) : Box (1-g y) (1+M) :=
    (show Box 1 (1:Rat) from ⟨by decide,Rat.le_refl⟩).sub (raw y)
  have s := sum_box ((List.finRange v).filter (fun z => !good z)) _ _ one
  rw [rat_sum_const] at s
  have a : Box (anchorSum (anchorNum (fun y => 1-g y) (fun y => !good y)))
      ((anchorReject good:Rat)*(1+M)) := by
    unfold anchorSum anchorNum
    rw [←sum_filter_as_ite]
    exact s
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  exact a.mul (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)

private theorem raw_marginal_bound (f : Fin v→Rat) (M : Rat) (v0 : 0<v)
    (b : ∀ y,Box (f y) M) :
    Box (anchorSum f/(v:Rat)) M := by
  let N := (v:Rat)
  have i := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have c := Rat.mul_inv_cancel N (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have s := sum_box (List.finRange v) f (fun _ => M) (fun y _ => b y)
  rw [rat_sum_const,List.length_finRange] at s
  have y := s.mul (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have e : N*M*N⁻¹=M := by grind
  rwa [e] at y

theorem SignedJointLaw.raw_first_bound (Q : SignedJointLaw v) (M : Rat) (v0 : 0<v)
    (b : ∀ x y,Box (Q.joint (x,y)) M) (x : Fin v) : Box (Q.first x) M := by
  have f := raw_marginal_bound (fun y => Q.joint (x,y)) M v0 (b x)
  rw [Q.row_sum,Rat.div_def,Rat.mul_comm (v:Rat),Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_one] at f
  exact f

theorem SignedJointLaw.raw_second_bound (Q : SignedJointLaw v) (M : Rat) (v0 : 0<v)
    (b : ∀ x y,Box (Q.joint (x,y)) M) (y : Fin v) : Box (Q.second y) M := by
  have f := raw_marginal_bound (fun x => Q.joint (x,y)) M v0 (fun x => b x y)
  rw [Q.col_sum,Rat.div_def,Rat.mul_comm (v:Rat),Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_one] at f
  exact f

theorem SignedJointLaw.filled_omit_row (Q : SignedJointLaw v) (good : Fin v→Bool)
    (M : Rat) (M0 : 0≤M) (v0 : 0<v) (raw : ∀ x y,Box (Q.joint (x,y)) M)
    (x : Fin v) (kept : good x=true) :
    Box (Q.fillRow good x-Q.first x) (SignedJointLaw.fillError good M) := by
  have r := average_defect (fun y => Q.joint (x,y)) good M M0 v0 (raw x)
  have e : (fun y => Q.fill good x y)=(fun y => Q.joint (x,y)+
      anchorNum (fun y => 1-Q.joint (x,y)) (fun y => !good y) y) := by
    funext y
    cases h : good y <;> simp only [SignedJointLaw.fill,anchorNum,kept,h,
      Bool.true_and,Bool.false_eq_true,Bool.not_true,Bool.not_false,ite_true,ite_false,Rat.add_zero] <;> grind
  have vm := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have row : Q.fillRow good x-Q.first x=
      anchorSum (anchorNum (fun y => 1-Q.joint (x,y)) (fun y => !good y))/(v:Rat) := by
    change anchorSum (fun y => Q.fill good x y)/(v:Rat)-Q.first x=_
    rw [e]
    unfold anchorSum
    rw [rat_sum_map_add]
    change (anchorSum (fun y => Q.joint (x,y))+anchorSum (anchorNum (fun y => 1-Q.joint (x,y)) (fun y => !good y)))/(v:Rat)-Q.first x=_
    rw [Q.row_sum]
    simp only [Rat.div_def,Rat.add_mul]
    rw [Rat.mul_comm (v:Rat) (Q.first x),Rat.mul_assoc,vm,Rat.mul_one]
    rw [Rat.add_comm (Q.first x),Rat.add_sub_cancel]
    rfl
  rwa [←row] at r

theorem SignedJointLaw.filled_omit_col (Q : SignedJointLaw v) (good : Fin v→Bool)
    (M : Rat) (M0 : 0≤M) (v0 : 0<v) (raw : ∀ x y,Box (Q.joint (x,y)) M)
    (y : Fin v) (kept : good y=true) :
    Box (Q.fillCol good y-Q.second y) (SignedJointLaw.fillError good M) := by
  let R : SignedJointLaw v := ⟨Q.second,Q.first,fun e => Q.joint (e.2,e.1),Q.col_sum,Q.row_sum,Q.second_sum,Q.first_sum⟩
  have eq : R.fillRow good y=Q.fillCol good y := by
    unfold SignedJointLaw.fillRow SignedJointLaw.fillCol
    congr 1
    congr 1
    funext x
    change (if good y && good x then Q.joint (x,y) else 1)=_
    rw [Bool.and_comm]
    rfl
  have a := R.filled_omit_row good M M0 v0 (fun x y => raw y x) y kept
  rwa [eq] at a

theorem SignedJointLaw.fill_error_nonneg {good : Fin v→Bool} {M : Rat} (M0 : 0≤M) :
    0≤SignedJointLaw.fillError good M :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind))
    (by
      cases v
      · decide +kernel
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_succ _))))

theorem SignedJointLaw.fill_bad_row (Q : SignedJointLaw v) (good : Fin v→Bool) (v0 : 0<v)
    (x : Fin v) (bad : good x=false) : Q.fillRow good x=1 := by
  have e : Q.fill good x=fun _ => 1 := by
    funext y
    simp [SignedJointLaw.fill,bad]
  rw [SignedJointLaw.fillRow,e,anchorSum,rat_sum_const,List.length_finRange,Rat.mul_one,Rat.div_def,
    Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]

private theorem hole_total (good : Fin v→Bool) (M : Rat) :
    anchorSum (fun y => if good y then 0 else M)=(anchorReject good:Rat)*M := by
  unfold anchorSum anchorReject
  have a : (fun y => if good y then 0 else M)=(fun y => if !good y then M else 0) := by
    funext y
    cases good y <;> rfl
  rw [a,←sum_filter_as_ite,rat_sum_const]

/-- Degree-normalized total distortion is O(number of missing
labels divided by order), including entire bad rows. -/
theorem SignedJointLaw.filled_mean_error (Q : SignedJointLaw v) (good : Fin v→Bool)
    (M : Rat) (M0 : 0≤M) (v0 : 0<v) (raw : ∀ x y,Box (Q.joint (x,y)) M) :
    Box (Q.fillMean good-1) (2*SignedJointLaw.fillError good M) := by
  let e := SignedJointLaw.fillError good M
  let N := (v:Rat)
  have e0 : 0≤e := SignedJointLaw.fill_error_nonneg M0
  have n := Rat.natCast_pos.mpr v0
  have i := Rat.le_of_lt (Rat.inv_pos.mpr n)
  have ni := Rat.mul_inv_cancel N (Rat.ne_of_gt n)
  let c := fun x => e+(if good x then 0 else 1+M)
  have h (x : Fin v) (_ : x∈List.finRange v) : Box (Q.fillRow good x-Q.first x) (c x) := by
    cases z : good x
    · rw [Q.fill_bad_row good v0 x z]
      have f := (show Box 1 (1:Rat) from ⟨by decide,Rat.le_refl⟩).sub (Q.raw_first_bound M v0 raw x)
      exact f.weaken (by simp only [c,z,Bool.false_eq_true,ite_false]; grind)
    · have d := Q.filled_omit_row good M M0 v0 raw x z
      simpa only [c,z,ite_true,Rat.add_zero] using d
  have mass := sum_box (List.finRange v) _ _ h
  change Box (anchorSum (fun y => Q.fillRow good y-Q.first y)) (anchorSum c) at mass
  have lhs : anchorSum (fun y => Q.fillRow good y-Q.first y)=anchorSum (Q.fillRow good)-N := by
    change ((List.finRange v).map (fun y => Q.fillRow good y-Q.first y)).sum=_
    rw [rat_sum_map_sub,←anchorSum,←anchorSum,Q.first_sum]
  have rhs : anchorSum c=N*e+(anchorReject good:Rat)*(1+M) := by
    unfold c
    change ((List.finRange v).map (fun y => e+(if good y then 0 else 1+M))).sum=_
    rw [rat_sum_map_add,rat_sum_const,List.length_finRange,←anchorSum,hole_total]
  rw [lhs,rhs] at mass
  have s := mass.mul (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have eq : (anchorSum (Q.fillRow good)-N)*N⁻¹=Q.fillMean good-1 := by
    unfold SignedJointLaw.fillMean
    simp only [Rat.div_def]
    grind
  have er : (N*e+(anchorReject good:Rat)*(1+M))*N⁻¹=2*e := by
    change (N*((anchorReject good:Rat)*(1+M)/N)+(anchorReject good:Rat)*(1+M))*N⁻¹=
      2*((anchorReject good:Rat)*(1+M)/N)
    simp only [Rat.div_def]
    grind
  rwa [eq,er] at s

theorem signed_abs_le {a M : Rat} (b : Box a M) : a.abs≤M := by
  unfold Rat.abs
  split
  · exact b.2
  · simpa only [Rat.neg_neg] using Rat.neg_le_neg b.1

theorem SignedJointLaw.filled_first_distortion (Q : SignedJointLaw v) (good : Fin v→Bool)
    (v0 : 0<v) (d M : Rat) (d0 : 0<d) (M0 : 0≤M)
    (b : ∀ x y,d≤Q.fill good x y ∧ Q.fill good x y≤M)
    (raw : ∀ x y,Box (Q.joint (x,y)) M)
    (small : SignedJointLaw.fillError good M≤1/4) :
    let J := Q.filledLaw good v0 d M d0 b
    let e := SignedJointLaw.fillError good M
    (∀ x,good x=true→Box (J.first x-Q.first x) (2*(e+2*e*M))) ∧
    (∀ x,Box (J.first x-Q.first x) (3*M)) ∧
    (anchorSum (fun x => (J.first x-Q.first x).abs)≤
      (v:Rat)*(2*(e+2*e*M))+(anchorReject good:Rat)*(3*M)) := by
  let J := Q.filledLaw good v0 d M d0 b
  let e := SignedJointLaw.fillError good M
  let T := Q.fillMean good
  have v1 := Q.filled_mean_error good M M0 v0 raw
  let Half : Rat := 1/2
  have h : Half≤T := by
    have s := v1.1
    change -(2*e)≤T-1 at s
    have k : (2:Rat)*(1/4)=Half := by decide +kernel
    have n := Rat.mul_le_mul_of_nonneg_left small (by decide : (0:Rat)≤2)
    rw [k] at n
    have l : 1-Half=Half := by decide +kernel
    grind
  have t0 : 0<T := by
    have a : 0<Half := by decide +kernel
    grind
  have Tinv := Rat.le_of_lt (Rat.inv_pos.mpr t0)
  have cm := Rat.inv_mul_cancel T (Rat.ne_of_gt t0)
  have cap : T⁻¹≤2 := by
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [cm]
    have t := Rat.mul_le_mul_of_nonneg_left h (by decide : (0:Rat)≤2)
    have m : (2:Rat)*Half=1 := by decide +kernel
    rwa [m] at t
  have hg := Q.fill_marginal_bounds good v0 d M b
  have hb (x) : Box (Q.first x) M := Q.raw_first_bound M v0 raw x
  have op (x) : Box (J.first x) (2*M) := by
    have q : 0≤Q.fillRow good x := Rat.le_trans (Rat.le_of_lt d0) (hg.1 x).1
    have upper := rat_mul_le_pair cap (hg.1 x).2 q (by decide)
    change Box (T⁻¹*Q.fillRow good x) (2*M)
    exact ⟨by
      have z := Rat.mul_nonneg Tinv q
      have r := Rat.mul_nonneg (by decide : (0:Rat)≤2) M0
      grind,upper⟩
  have all x : Box (J.first x-Q.first x) (3*M) := by
    have z := (op x).sub (hb x)
    have same : 2*M+M=3*M := by grind
    rwa [same] at z
  have fine (x) (yes : good x=true) : Box (J.first x-Q.first x) (2*(e+2*e*M)) := by
    have fill := Q.filled_omit_row good M M0 v0 raw x yes
    have dx := fill.add (v1.neg.mul (hb x))
    have f0 : Box T⁻¹ (2:Rat) := ⟨by grind,cap⟩
    have mx := f0.mul dx
    have bill : T⁻¹*((Q.fillRow good x-Q.first x)+(-(T-1))*Q.first x)=J.first x-Q.first x := by
      change T⁻¹*((Q.fillRow good x-Q.first x)+(-(T-1))*Q.first x)=T⁻¹*Q.fillRow good x-Q.first x
      grind
    change Box (T⁻¹*((Q.fillRow good x-Q.first x)+(-(T-1))*Q.first x)) (2*(e+2*e*M)) at mx
    rwa [bill] at mx
  refine ⟨fine,all,?_⟩
  let B := 2*(e+2*e*M)
  have e0 : 0≤e := SignedJointLaw.fill_error_nonneg M0
  have B0 : 0≤B := by
    have m := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) e0) M0
    exact Rat.mul_nonneg (by decide) (Rat.add_nonneg e0 m)
  have f (x : Fin v) (_ : x∈List.finRange v) :
      (J.first x-Q.first x).abs≤B+(if good x then 0 else 3*M) := by
    cases yes : good x
    · simp only [Bool.false_eq_true,ite_false]
      have q := signed_abs_le (all x)
      grind
    · simp only [ite_true,Rat.add_zero]
      exact signed_abs_le (fine x yes)
  have t := rat_sum_map_le (List.finRange v) (fun x => (J.first x-Q.first x).abs)
    (fun x => B+(if good x then 0 else 3*M)) f
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange,←anchorSum,←anchorSum,hole_total] at t
  exact t

end BHPT.AtomPrep
