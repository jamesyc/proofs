module
public import BHPT.PathDReceiptPrices

@[expose] public section

namespace BHPT.PathCase.StageG.Arm.Nominal
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine BHPT.TerminalMoments
variable (M : Nominal)

theorem bump_ticket_bounds {μ ξ : Rat} (μ0 : 0<μ) (ξ0 : 0≤ξ)
    (ξmax : ξ≤selectNoise μ*(M.b:Rat)) (heavy : 16≤μ*(M.b:Rat))
    (μlim : M.terminal+μ≤M.prior^2) (j0 : M.j≤M.b) (jq : M.j≤M.q)
    (large : drawCutoff μ≤M.b) (T1 : M.terminal≤1) :
    let P := M.bump_draw μ0 ξ0 ξmax μlim j0 jq large
    M.rowTicket μ ξ P.rowDebt ≤ 16*μ*(M.b:Rat) ∧
    M.colTicket μ ξ P.colDebt ≤ 18*μ*(M.b:Rat) ∧
    M.pinTicket μ ξ P.colDebt ≤ 14*μ*(M.b:Rat) ∧
    M.poolTicket μ ξ P.rowDebt ≤ 27*μ*(M.b:Rat) ∧
    M.hitTicket μ ξ P.rowDebt ≤ 27*μ*(M.b:Rat) := by
  intro P
  let B := (M.b:Rat)
  have f := Rat.mul_nonneg (Rat.le_of_lt μ0) (Rat.le_of_lt M.b0)
  have h := (natCeil_between (2*μ*(M.b:Rat))
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt μ0)) (Rat.le_of_lt M.b0))).2
  change (M.rowOvershoot μ:Rat)<2*μ*B+1 at h
  have R : P.rowDebt≤12*μ*B := by
    change (M.rowOvershoot μ:Rat)+B*selectNoise μ≤12*μ*B
    unfold selectNoise at *
    simp only [Rat.div_def] at *
    grind only
  have C : P.colDebt≤12*μ*B := by
    change ((4*(M.rowOvershoot μ+1):Nat):Rat)+B*selectNoise μ≤12*μ*B
    unfold selectNoise at *
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.div_def] at *
    grind only
  have ji : (M.j:Rat)≤B := Rat.natCast_le_natCast.mpr j0
  have J := Rat.mul_le_mul_of_nonneg_right ji (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤4) (Rat.le_of_lt μ0))
  have e := Rat.mul_le_mul_of_nonneg_right T1 (Rat.natCast_nonneg (a:=M.j))
  have e1 : M.endCenter≤B := Rat.le_trans (by simpa only [endCenter,Rat.one_mul] using e) ji
  have e2 := Rat.mul_le_mul_of_nonneg_left e1 (Rat.le_of_lt μ0)
  unfold selectNoise at ξmax
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [rowTicket,colTicket,pinTicket,poolTicket,hitTicket] <;>
    grind only

end BHPT.PathCase.StageG.Arm.Nominal
