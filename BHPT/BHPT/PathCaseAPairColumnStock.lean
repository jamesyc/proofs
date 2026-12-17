module
public import BHPT.PathCaseAPairColumns

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.PathInteriorProbe
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K r : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    {home : Fin g→Fin v→Prop} (Q : BulkGround home r)
    (P : BulkPaint v g c) (I : BulkInk c) (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)
    {ρ A : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (A0 : 0≤A)

include pos in
private theorem inverse_fee {d : Rat} (h : ρ≤d) : 0≤d⁻¹ ∧ d⁻¹≤ρ⁻¹ := by
  have d0 : 0<d := Rat.not_le.mp (fun x=>Rat.not_le.mpr pos (Rat.le_trans h x))
  have a := Rat.le_of_lt (Rat.inv_pos.mpr d0)
  have b := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  refine ⟨a,?_⟩
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.inv_mul_cancel d (Rat.ne_of_gt d0)]
  have p := Rat.mul_le_mul_of_nonneg_left h b
  rwa [Rat.inv_mul_cancel ρ (Rat.ne_of_gt pos)] at p

def amplitude (v : Nat) (A ρ : Rat) :=
  (A/(v:Rat))*(ρ⁻¹*ρ⁻¹)

include pos A0 in
theorem amplitude_nonneg (v0 : 0<v) : 0≤amplitude v A ρ := by
  have a := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  exact Rat.mul_nonneg (Rat.mul_nonneg A0
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))) (Rat.mul_nonneg a a)

include supply pos A0 in
theorem coefficient (v0 : 0<v) (y z : Fin v) (i : Fin g)
    (cap : S.pathPairInterior mark i y z≤A*(v:Rat)) :
    Box (weight Q S mark y z i*BulkGauge.gain P (InteriorProbe.ports Q I y z i)) (amplitude v A ρ) := by
  classical
  by_cases ok : Q.common i [y,z]
  · have x := inverse_fee pos (supply.fresh i y (ok.1 y (by simp)) _ (.inl rfl))
    have y' := inverse_fee pos (supply.fresh i z (ok.1 z (by simp)) _ (.inl rfl))
    have N0 := Rat.natCast_pos.mpr v0
    have V0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=2) N0))
    have load0 := Rat.mul_nonneg (S.path_pair_interior_nonneg mark i y z) V0
    have load := Rat.mul_le_mul_of_nonneg_right cap V0
    have norm : A*(v:Rat)*((v:Rat)^2)⁻¹=A/(v:Rat) := by
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev,Rat.div_def]
      have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt N0)
      grind
    rw [norm] at load
    have joint := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right x.2 y'.1)
      (Rat.mul_le_mul_of_nonneg_left y'.2 (Rat.le_of_lt (Rat.inv_pos.mpr pos)))
    have joint0 := Rat.mul_nonneg x.1 y'.1
    have good := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right load joint0)
      (Rat.mul_le_mul_of_nonneg_left joint
        (Rat.mul_nonneg A0 (Rat.le_of_lt (Rat.inv_pos.mpr N0))))
    simp only [weight,InteriorProbe.ports,ite_eq_left ok,BulkGauge.gain,List.map_cons,List.prod_cons,
      List.map_nil,List.prod_nil,Rat.mul_one]
    have nonneg : 0≤amplitude v A ρ := amplitude_nonneg pos A0 v0
    exact ⟨Rat.le_trans (show -amplitude v A ρ≤0 by grind)
      (Rat.mul_nonneg load0 joint0),good⟩
  · simp only [weight,ite_eq_right ok,Rat.zero_mul]
    have c := amplitude_nonneg pos A0 v0
    exact ⟨by grind,c⟩

variable (v0 : 0<v) (cap : ∀ i y z,S.pathPairInterior mark i y z≤A*(v:Rat))

noncomputable def menu : List (BulkColumn v g c) :=
  (List.finRange v).flatMap fun y=>(List.finRange v).map fun z=>
    column Q P I S mark y z (amplitude v A ρ) (amplitude_nonneg pos A0 v0)
      (fun i=>coefficient Q P I S mark supply pos A0 v0 y z i (cap i y z))

theorem menu_mem (y z : Fin v) :
    column Q P I S mark y z (amplitude v A ρ) (amplitude_nonneg pos A0 v0)
      (fun i=>coefficient Q P I S mark supply pos A0 v0 y z i (cap i y z))∈
    menu Q P I S mark supply pos A0 v0 cap :=
  List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩

theorem menu_count : (menu Q P I S mark supply pos A0 v0 cap).length=v^2 := by
  unfold menu
  simp only [List.length_flatMap,List.length_map,List.length_finRange,DegreeLedger.sum_map_const,Nat.pow_two]

end BHPT.AtomPrep.PinMerge.PathInteriorProbe
