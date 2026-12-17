module
public import BHPT.PathMarketPerturb

@[expose] public section

/-! Quantitative perturbation of the exact two D bills. These
premises are normalized prices, so checking them no longer requires
repeating the seven physical/slot comparisons in Arm.Fit. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
namespace Nominal
variable (M : Nominal)

def edgeNoise (a r z : Rat) :=
  (M.weight*M.density)⁻¹*(2*(a+r))+
    (M.weight^2*M.density^2)⁻¹*(2*((M.j:Rat)*z+M.hits*r))

def slotNoise (z : Rat) := (M.weight*M.density)⁻¹*z

private theorem lock_at_one (w d : Rat) (n r : Nat) :
    Chain.lockPrice 0 w d 1 1 n r=(w^n*d^r)⁻¹ := by
  have pow (q : Nat) : (1:Rat)^q=1 := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Rat.pow_succ,ih,Rat.one_mul]
  simp only [Chain.lockPrice,pow,Rat.div_def,Rat.one_mul]

private theorem spread_minus (f A B x y a b : Rat) :
    (f*A)*(x-a)+(f*B)*(y-b)=f*((A*x+B*y)-(A*a+B*b)) := by grind only

private theorem spread_plus (f A B x y a b : Rat) :
    (f*A)*(x+a)+(f*B)*(y+b)=f*((A*x+B*y)+(A*a+B*b)) := by grind only

private theorem price_low {ε e center noise : Rat} (e0 : 0≤ε)
    (ticket : noise+36*ε≤e) (cap : center-noise≤1) :
    center-e≤(1-18*ε)*(center-noise) := by
  have h := Rat.mul_le_mul_of_nonneg_left cap (Rat.mul_nonneg (by decide : (0:Rat)≤18) e0)
  grind only

private theorem price_high {ε e center noise : Rat} (e0 : 0≤ε)
    (ticket : noise+36*ε≤e) (cap : center+noise≤1) :
    (1+36*ε)*(center+noise)≤center+e := by
  have h := Rat.mul_le_mul_of_nonneg_left cap (Rat.mul_nonneg (by decide : (0:Rat)≤36) e0)
  grind only

theorem fit_priced {ε a r z e : Rat} (e0 : 0≤ε) (e16 : ε≤1/16)
    (a0 : 0≤a) (r0 : 0≤r) (z0 : 0≤z)
    (pinOne : a+r≤M.anchor+M.vacancy*M.terminal*(M.j:Rat))
    (pinTwo : (M.j:Rat)*z+M.hits*r≤M.hits*(M.vacancy*M.vacancy*(M.j:Rat)))
    (slot : z≤M.hits)
    (eHalf : e≤1/2) (edgePay : M.edgeNoise a r z+36*ε≤e)
    (slotPay : M.slotNoise z+36*ε≤e)
    (edgeHalf : M.edgeCharge≤1/2) (slotHalf : M.slotCharge≤1/2) :
    Fit M.j M.q M.weight M.density (1-ε) (1+ε) (1-M.edgeCharge)
      (1-M.slotCharge) e M.vacancy M.terminal r M.anchor a M.hits z := by
  let w := M.weight
  let d := M.density
  let A := (w*d)⁻¹
  let B := (w^2*d^2)⁻¹
  let C := w⁻¹
  have w0 := M.weight_pos
  have d0 := M.dn
  have l0 : 0<1-ε := by grind only
  have h0 : 0<1+ε := by grind only
  have HA := path_lock_band (n:=1) (r:=1) w0 d0 e0 e16 (k:=3) (by decide) (by decide)
  have HB := path_lock_band (n:=2) (r:=2) w0 d0 e0 e16 (k:=3) (by decide) (by decide)
  have HC := path_lock_band (n:=1) (r:=0) w0 d0 e0 e16 (k:=3) (by decide) (by decide)
  have aBand : (1-18*ε)*A≤one w d (1-ε) (1+ε) ∧ one w d (1+ε) (1-ε)≤(1+36*ε)*A := by
    simpa only [A,Chain.lockPrice,Rat.pow_one] using HA
  have bBand : (1-18*ε)*B≤two w d (1-ε) (1+ε) ∧ two w d (1+ε) (1-ε)≤(1+36*ε)*B := HB
  have cBand : (1-18*ε)*C≤bare w d (1-ε) (1+ε) ∧ bare w d (1+ε) (1-ε)≤(1+36*ε)*C := by
    simpa only [C,Chain.lockPrice,Rat.pow_one,Rat.pow_zero,Rat.mul_one] using HC
  have χ0 : 0≤M.hits := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt d0)
  have edge : A*(2*(M.anchor+M.vacancy*M.terminal*(M.j:Rat)))+
      B*(2*(M.hits*(M.vacancy*M.vacancy*(M.j:Rat))))=M.edgeCharge := by
    simpa only [lock_at_one,Rat.pow_one] using M.edge_nominal
  have sn : ((2*M.q:Nat):Rat)*C + A*M.hits=M.slotCharge := by
    simpa only [lock_at_one,Rat.pow_one,Rat.pow_zero,Rat.mul_one] using M.slot_nominal
  have na : 0≤A := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos w0 d0))
  have nb : 0≤B := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0)))
  have g0 := Rat.natCast_nonneg (a:=M.j)
  have n2 := Rat.add_nonneg (Rat.mul_nonneg g0 z0) (Rat.mul_nonneg χ0 r0)
  have pn0 := Rat.add_nonneg a0 r0
  have pinN := Rat.mul_nonneg na (Rat.mul_nonneg (by decide : (0:Rat)≤2) pn0)
  have intN := Rat.mul_nonneg nb (Rat.mul_nonneg (by decide : (0:Rat)≤2) n2)
  have sN := Rat.mul_nonneg na z0
  have edgeW : A*(2*(a+r))+B*(2*((M.j:Rat)*z+M.hits*r))+36*ε≤e := edgePay
  have slotW : A*z+36*ε≤e := slotPay
  have edge1 : M.edgeCharge+(A*(2*(a+r))+B*(2*((M.j:Rat)*z+M.hits*r)))≤1 := by grind only
  have slot1 : M.slotCharge+A*z≤1 := by grind only
  have elo := Rat.mul_le_mul_of_nonneg_right aBand.1 (show 0≤2*(M.anchor+M.vacancy*M.terminal*(M.j:Rat))-2*(a+r) by grind only)
  have glo := Rat.mul_le_mul_of_nonneg_right bBand.1 (show
    0≤2*(M.hits*(M.vacancy*M.vacancy*(M.j:Rat)))-2*((M.j:Rat)*z+M.hits*r) by grind only)
  have ehi := Rat.mul_le_mul_of_nonneg_right aBand.2 (show 0≤2*(M.anchor+M.vacancy*M.terminal*(M.j:Rat))+2*(a+r) by grind only)
  have ghi := Rat.mul_le_mul_of_nonneg_right bBand.2 (show
    0≤2*(M.hits*(M.vacancy*M.vacancy*(M.j:Rat)))+2*((M.j:Rat)*z+M.hits*r) by grind only)
  have clo := Rat.mul_le_mul_of_nonneg_left cBand.1 (Rat.natCast_nonneg (a:=2*M.q))
  have chi := Rat.mul_le_mul_of_nonneg_left cBand.2 (Rat.natCast_nonneg (a:=2*M.q))
  have slo := Rat.mul_le_mul_of_nonneg_right aBand.1 (show 0≤M.hits-z by grind only)
  have shi := Rat.mul_le_mul_of_nonneg_right aBand.2 (Rat.add_nonneg χ0 z0)
  have el := price_low e0 edgeW (show M.edgeCharge-(A*(2*(a+r))+
    B*(2*((M.j:Rat)*z+M.hits*r)))≤1 by grind only)
  have eh := price_high e0 edgeW edge1
  have sl := price_low e0 slotW (show M.slotCharge-A*z≤1 by grind only)
  have sh := price_high e0 slotW slot1
  have c : 1-(1-M.edgeCharge)=M.edgeCharge := by grind only
  have g : 1-(1-M.slotCharge)=M.slotCharge := by grind only
  refine ⟨w0,d0,l0,h0,χ0,z0,?_,?_,?_,?_⟩
  · rw [c]
    have p := rat_add_le elo glo
    rw [spread_minus,edge] at p
    exact Rat.le_trans el p
  · rw [c]
    have p := rat_add_le ehi ghi
    rw [spread_plus,edge] at p
    exact Rat.le_trans p eh
  · rw [g]
    have eq : (1-18*ε)*C*(((2*M.q:Nat):Rat)-0) = ((2*M.q:Nat):Rat)*((1-18*ε)*C) := by
      grind only
    have t : (1-18*ε)*C*(((2*M.q:Nat):Rat)-0)≤((2*M.q:Nat):Rat)*bare w d (1-ε) (1+ε) := by
      rw [eq]
      exact clo
    have p := rat_add_le t slo
    rw [spread_minus,Rat.mul_zero,Rat.zero_add,Rat.mul_comm C _,sn] at p
    exact Rat.le_trans sl p
  · rw [g]
    have eq : (1+36*ε)*C*(((2*M.q:Nat):Rat)+0) = ((2*M.q:Nat):Rat)*((1+36*ε)*C) := by
      grind only
    have t : ((2*M.q:Nat):Rat)*bare w d (1+ε) (1-ε)≤(1+36*ε)*C*(((2*M.q:Nat):Rat)+0) := by
      rw [eq]
      exact chi
    have p := rat_add_le t shi
    rw [spread_plus,Rat.mul_zero,Rat.zero_add,Rat.mul_comm C _,sn] at p
    exact Rat.le_trans p sh

end Nominal
end BHPT.PathCase.StageG.Arm
