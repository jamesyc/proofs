module
public import BHPT.PathCaseACensorRoster
public import BHPT.AtomDecompItilt
public import BHPT.PathCaseAP1Degree

@[expose] public section

namespace BHPT.AtomPrep.Parity.Volume
open Decomp PathCase PTilt Coins Nibble PinMerge PinColor
variable {g n : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {C : Plans P} (U : Volume C n) (J : EdgeLaw (hostOrder n))
    (A : ParentLaws C (hostOrder n)) (L : SignedJointLaw (hostOrder n))

theorem path_paid_pair_mass (y z : Fin (hostOrder n)) :
    let I := U.input J A
    2*(U.ordinary:Rat)*BulkBoard.pathFlux L I y z+
      ((tipList C).map fun t=>A.shifted I.shift t y+A.shifted I.shift t z).sum =
      (2*(hostBudget n:Rat))*p1Joint L I y z := by
  intro I
  let b : Rat := hostBudget n
  let φ := BulkBoard.pathFlux L I y z
  let x := ((tipList C).map fun t=>A.shifted I.shift t y+A.shifted I.shift t z).sum
  let m := I.endMass+I.endpointBias y+I.endpointBias z+I.LMass*(I.shift y+I.shift z)
  have b0 : 0<b := Rat.natCast_pos.mpr U.positive
  have b₂ := Rat.mul_inv_cancel b (Rat.ne_of_gt b0)
  have t₂ := Rat.mul_inv_cancel (2:Rat) (by decide)
  have h := U.endpoint_total J A y z
  change ((tipList C).map fun t=>(A.shifted I.shift t y+A.shifted I.shift t z)/2).sum/b=m at h
  simp only [Rat.div_def,Rat.mul_comm _ (2:Rat)⁻¹,rat_sum_map_scale] at h
  change (2:Rat)⁻¹*x*b⁻¹=m at h
  have eq : p1Joint L I y z=(U.ordinary:Rat)/b*φ+m := by
    unfold p1Joint m
    change (U.ordinary:Rat)/b*φ+I.endMass+I.endpointBias y+I.endpointBias z+I.LMass*(I.shift y+I.shift z)=_
    grind
  rw [eq,←h]
  change 2*(U.ordinary:Rat)*φ+x=2*b*((U.ordinary:Rat)/b*φ+((2:Rat)⁻¹*x*b⁻¹))
  simp only [Rat.div_def]
  grind

theorem path_paid_pair_room (y z : Fin (hostOrder n)) {d : Rat}
    (upper : p1Joint L (U.input J A) y z≤d) (d0 : 0≤d) :
    let I := U.input J A
    2*(U.ordinary:Rat)*BulkBoard.pathFlux L I y z+
      ((tipList C).map fun t=>A.shifted I.shift t y+A.shifted I.shift t z).sum ≤
      ((hostOrder n:Nat):Rat)^2*d := by
  intro I
  rw [U.path_paid_pair_mass J A L y z]
  have h0 : 0≤2*(hostBudget n:Rat) := Rat.mul_nonneg (by decide : (0:Rat)≤2) Rat.natCast_nonneg
  have s := Rat.mul_le_mul_of_nonneg_left upper h0
  apply Rat.le_trans s
  apply Rat.mul_le_mul_of_nonneg_right _ d0
  rw [←Rat.natCast_ofNat,←Rat.natCast_mul,←Rat.natCast_pow]
  apply Rat.natCast_le_natCast.mpr
  unfold hostOrder hostBudget
  rw [Nat.pow_two]
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right (2*n+1) (Nat.le_succ (2*n))

end BHPT.AtomPrep.Parity.Volume
