module
public import BHPT.PathEClockBase
public import BHPT.PathDPriceFromTicks

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def dVacFloor : Rat := U.freeFloor/2
def dTermFloor : Rat := (2*(U.v:Rat))⁻¹
def dGuestFloor : Rat := (U.w:Rat)⁻¹
def dEdgeFloor : Rat := U.densityInv⁻¹

theorem d_stock_rates (large : U.threshold≤b) :
    let M := U.armNominal large
    U.dVacFloor≤M.vacancy ∧ U.dTermFloor≤M.terminal ∧
    U.dGuestFloor*(b:Rat)≤(U.middle b:Rat) ∧ U.dEdgeFloor≤U.physicalDensity b := by
  let M := U.armNominal large
  let B := (b:Rat)
  let N := hostOrder b
  have b0 := M.b0
  have bN := Rat.le_of_lt b0
  have n2 : 2*b≤N := by unfold N hostOrder;omega
  have S := U.arm_weight_lower large
  have lower := Rat.mul_le_mul_of_nonneg_right (U.beforeFree_lower large) bN
  have strict := Rat.le_trans lower S
  refine ⟨?_,?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (by decide +kernel : (0:Rat)<2) b0)
    change (U.freeFloor/2)*(2*B)≤M.vacancy*(2*B)
    have a : (U.freeFloor/2)*(2*B)=U.freeFloor*B := by
      simp only [Rat.div_def];grind only
    rw [a]
    change U.freeFloor*B≤M.weight at strict
    change U.freeFloor*B≤2*B*M.vacancy at strict
    rwa [Rat.mul_comm M.vacancy (2*B)]
  · have rows := (U.row_sizes large).2.2.1
    have rm := (U.row_sizes large).2.2.2.2.2
    have q := (U.stocks large).duties
    have q2 : 2*U.v*U.rows b≤4*U.v*U.pending b := by
      have dd : U.rows b≤2*U.pending b := by omega
      have h := Nat.mul_le_mul_left (2*U.v) dd
      exact (show 2*U.v*(2*U.pending b)=4*U.v*U.pending b by
        rw [show (4:Nat)=2*2 by decide]; ac_rfl) ▸ h
    rw [rm] at q
    have p := Nat.le_trans n2 (Nat.le_trans q q2)
    have p2 : b≤2*U.v*U.pending b := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
      simpa only [show 4*U.v*U.pending b=2*(2*U.v*U.pending b) by
        rw [show (4:Nat)=2*2 by decide,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]] using p
    have R : 0<2*(U.v:Rat) := Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.2.1)
    apply Rat.le_of_mul_le_mul_left _ R
    rw [dTermFloor,Rat.mul_inv_cancel _ (Rat.ne_of_gt R)]
    apply Rat.le_of_mul_le_mul_right _ b0
    change 1*B≤(2*(U.v:Rat))*M.terminal*B
    rw [Rat.one_mul,Rat.mul_assoc,show M.terminal*B=(M.q:Rat) from M.terminals]
    change (b:Rat)≤2*(U.v:Rat)*(U.pending b:Rat)
    simpa only [B,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr p2
  · have wp := U.positive.2.2.1
    have c := Nat.mod_add_div N U.w
    have m := Nat.mod_lt N wp
    have j : 1≤U.middle b := (U.row_sizes large).2.1 |> fun h=>by omega
    have ju := Nat.mul_le_mul_left U.w j
    rw [Nat.mul_one] at ju
    have w2 : N≤2*(U.w*U.middle b) := by
      change N%U.w+U.w*U.middle b=N at c
      omega
    have p := Nat.le_trans n2 w2
    have q := Nat.le_of_mul_le_mul_left p (by decide : 0<2)
    have wp0 := Rat.natCast_pos.mpr wp
    apply Rat.le_of_mul_le_mul_left _ wp0
    change (U.w:Rat)*((U.w:Rat)⁻¹*B)≤(U.w:Rat)*(U.middle b:Rat)
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt wp0),Rat.one_mul]
    simpa only [B,Rat.natCast_mul] using Rat.natCast_le_natCast.mpr q
  · have i0 : 0<U.densityInv := Rat.mul_pos (by decide +kernel) (Rat.mul_pos
      (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.1))
    apply Rat.le_of_mul_le_mul_left _ i0
    change U.densityInv*U.densityInv⁻¹≤_
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt i0)]
    have p := Rat.mul_le_mul_of_nonneg_left (U.paidDensity_unit large).2 (Rat.le_of_lt i0)
    exact Rat.le_trans (U.amp_density_paid large) p

end BHPT.PathCase.StageG.Orders
