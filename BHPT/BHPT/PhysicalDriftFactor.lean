module
public import BHPT.PhysicalPaintFactor

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState BulkSnapshot Binary Expansion Decomp.Stage


namespace Price
variable {v w d j m c : Nat} {C α ρ F β ζ e δ τ a : Rat}

local notation "V" => (v:Rat)
local notation "W" => (w:Rat)

def rowCap (C : Rat) := rowSlope C+C^4

def driftSlope (C a : Rat) (c : Nat) :=
  12*rowCap C*(c:Rat)*a+10*(a*C^4)/16+48*(a*C*C*(rowSlope C*C+2*C^4*C+rowSlope C))

def totalSlope (C α ρ F β : Rat) (c : Nat) :=
  paintSlope C α ρ F β+(80*(ρ⁻¹*α)+3)+2*driftSlope C (ρ⁻¹*α) c

theorem row_pos (c0 : 0≤C) : 0<rowSlope C ∧ 0<rowCap C := by
  have s : 0≤C^5 := Rat.pow_nonneg c0
  have z : 0≤C^4 := Rat.pow_nonneg c0
  unfold rowCap rowSlope
  grind only

theorem total_nonneg (c0 : 0≤C) (α0 : 0≤α) (p : 0<ρ) (f0 : 0≤F) (b0 : 0≤β) :
    0≤totalSlope C α ρ F β c := by
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have a0 := Rat.mul_nonneg p0 α0
  have s := Rat.le_of_lt (row_pos c0).1
  have R := Rat.le_of_lt (row_pos c0).2
  have cc : 0≤C^4 := Rat.pow_nonneg c0
  have h : 0≤ρ⁻¹*α*C*C*(rowSlope C*C+2*C^4*C+rowSlope C) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a0 c0) c0)
      (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg s c0)
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) cc) c0)) s)
  have x := Rat.mul_nonneg (Rat.mul_nonneg R (Rat.natCast_nonneg (a:=c))) a0
  have y := Rat.mul_nonneg a0 cc
  have z := paint_nonneg c0 α0 p f0 b0
  unfold totalSlope driftSlope
  grind only

theorem three_bound (c0 : 0≤C) (ds : δ≤τ) (es : e≤τ)
    (masks : ((j+3*m:Nat):Rat)/V≤τ) :
    threeError v C δ e j m≤τ*rowSlope C := by
  have l := Rat.mul_le_mul_of_nonneg_right masks c0
  have e := Rat.mul_le_mul_of_nonneg_right es (Rat.pow_nonneg (n:=5) c0)
  unfold threeError unitError rowSlope
  simp only [Rat.div_def] at l ⊢
  grind only

theorem row_bound (v0 : 0<v) (c0 : 0≤C)
    (row : β≤τ*rowSlope C) (rail : (d:Rat)/V≤τ) :
    rowLoss v d C β≤V*(τ*rowCap C) := by
  have vp := Rat.natCast_pos.mpr v0
  have r := Rat.mul_le_mul_of_nonneg_right rail (Rat.le_of_lt vp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vp)] at r
  have l := Rat.mul_le_mul_of_nonneg_right row (Rat.le_of_lt vp)
  have h := Rat.mul_le_mul_of_nonneg_right r (Rat.pow_nonneg (n:=4) c0)
  unfold rowLoss rowCap
  grind only

theorem direct_bound (c0 : 0≤C)
    (row : β≤τ*rowSlope C) (rail : (d:Rat)/V≤τ) :
    directLoss v d C β≤τ*(rowSlope C*C+2*C^4*C+rowSlope C) := by
  have l := Rat.mul_le_mul_of_nonneg_right rail (Rat.mul_nonneg (Rat.pow_nonneg (n:=4) c0) c0)
  have h := Rat.mul_le_mul_of_nonneg_right row c0
  unfold directLoss
  simp only [Rat.div_def] at l ⊢
  grind only

theorem cross_bound (w0 : 0<w) (c0 : 0≤C) (a0 : 0≤a)
    (host : 1/W≤τ) :
    crossBudget v w a C≤V^2*(τ*(10*(a*C^4)/16)) := by
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg Rat.natCast_nonneg)
  have wp := Rat.natCast_pos.mpr w0
  have j := Rat.mul_nonneg a0 (Rat.pow_nonneg (n:=4) c0)
  have inv : 1/(16*W)=1/W*(1/16) := by
    have d := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.mul_pos
      (show (0:Rat)<16 by decide) wp))
    have p := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt wp)
    grind only
  have k := Rat.mul_le_mul_of_nonneg_right host j
  have ck := Rat.mul_le_mul_of_nonneg_right k (show (0:Rat)≤10/16 by grind only)
  simp only [Rat.div_def,Rat.one_mul] at inv ck ⊢
  rw [inv]
  grind only

theorem drift_bound (w0 : 0<w) (v0 : 0<v) (c0 : 0≤C) (a0 : 0≤a)
    (row : β≤τ*rowSlope C) (rail : (d:Rat)/V≤τ) (host : 1/W≤τ) :
    driftBill v d w c a C β ≤ V^2*(τ*driftSlope C a c) := by
  have vn : 0≤V := Rat.natCast_nonneg
  have h := Rat.mul_le_mul_of_nonneg_right (row_bound v0 c0 row rail)
    (Rat.mul_nonneg (Rat.mul_nonneg vn (Rat.natCast_nonneg (a:=c))) a0)
  have k := Rat.mul_le_mul_of_nonneg_right (direct_bound c0 row rail)
    (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) vn) (Rat.mul_nonneg (Rat.mul_nonneg a0 c0) c0))
  have x := cross_bound (v:=v) w0 c0 a0 host
  unfold driftBill singleLoss driftSlope
  grind only

theorem skeleton_bound (v0 : 0<v) (a0 : 0≤a) (host : 1/W≤τ) (small : 1/V≤τ) :
    skeletonFee v w a ≤ τ*(80*a) := by
  have vpos := Rat.natCast_pos.mpr v0
  have hi := Rat.inv_mul_cancel _ (Rat.ne_of_gt vpos)
  have x := Rat.mul_le_mul_of_nonneg_right host a0
  have y := Rat.mul_le_mul_of_nonneg_right small a0
  unfold skeletonFee
  calc
    _ = 70*(1/W*a)+10*(1/V*a) := by
      simp only [Rat.div_def]
      grind only
    _ ≤ _ := by grind only

end Price

namespace Price
variable {C α ρ F β β' : Rat}

theorem paint_mono (c0 : 0≤C) (a0 : 0≤α) (p : 0<ρ) (bound : β≤β') :
    paintSlope C α ρ F β≤paintSlope C α ρ F β' := by
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have k := Rat.mul_le_mul_of_nonneg_right bound (Rat.mul_nonneg p0 a0)
  have j := Rat.mul_le_mul_of_nonneg_right bound
    (Rat.mul_nonneg p0 (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg p0 a0) c0) c0))
  unfold paintSlope lampSlope oldSlope linkSlope
  grind only

end Price


variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {X : U.Scaffold v} {R : D.Expansion} (J : TipBook R X n)
    {c : Nat} {B : BulkPaint v g c} {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {q j m D₀ : Nat} {C α ρ δ e τ : Rat}


theorem total_debit_scaled {w d c₀ : Nat} {β : Rat} (few : g≤2*v) (w0 : 0<w) (c0 : 0≤C)
    (a0 : 0≤α) (p : 0<ρ) (z0 : 0≤M.ζ) (z1 : M.ζ≤1) (zs : M.ζ≤τ)
    (ds : δ≤τ) (es : e≤τ) (e0 : 0≤e)
    (rare : ((J.a*D₀:Nat):Rat)/(v:Rat)≤τ)
    (quota : (q:Rat)/((2^B.rounds:Nat):Rat)≤τ)
    (guard : (j:Rat)/(v:Rat)≤τ) (blocked : (m:Rat)/(v:Rat)≤τ)
    (row : β≤τ*Price.rowSlope C) (rail : (d:Rat)/(v:Rat)≤τ)
    (host : 1/(w:Rat)≤τ) (tiny : 1/(v:Rat)≤τ) (bank : B.bank.scale*A.upper≤(c₀:Rat)) :
    X.totalDebit J A M q j m α ρ ρ C δ e β τ τ τ w d c₀ D₀ ≤
      (v:Rat)^2*(τ*Price.totalSlope C α ρ J.M (c₀:Rat) c₀) := by
  have np : 0≤(v:Rat)^2 := Rat.pow_nonneg Rat.natCast_nonneg
  have s := physical_debit_scaled J M few c0 a0 p z0 z1 zs ds es e0 rare quota guard blocked
  have h := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left (Price.paint_mono (F:=J.M) c0 a0 p bank) (Rat.le_trans e0 es)) np
  have i := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p)) a0
  have k := Rat.mul_le_mul_of_nonneg_left (Price.skeleton_bound J.v0 i host tiny) np
  have l := Price.drift_bound (c:=c₀) w0 J.v0 c0 i row rail host
  unfold totalDebit Price.totalSlope
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
