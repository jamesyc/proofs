module
public import BHPT.PathProgramOldWidthRate
public import BHPT.PathProgramNativeCuts

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments FamilyAnchorState NativeAnchorRun
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "D₀" => (2*hubQuota w K N)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "crop" => (A.S.trim A.C A.high A.ok)
local notation "α" => (pathAmp c)
local notation "Λ" => (primaryMax c+primaryMin c/2)
local notation "ρ" => G.jointFloor
local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub r)
local notation "Offer" => (A.offer c0 B T)
local notation "S" => (A.priorSnapshot B T c0)
local notation "AP" => (A.priorPaint B T)
local notation "ink" => SColorScale.ink
local notation "sup" => (T.ink_supply A.Z.steps B.scale preGround)
set_option quotPrecheck false
local notation "pos" => G.joint_floor.1
local notation "cutCost" => (A.S.costed A.C A.high A.ok l0)
local notation "baseCost" => (A.S.uncut_costed l0)
local notation "rate" => (A.rate c0 cut s stock fine)
local notation "V0" => (Nat.succ_pos _)
set_option quotPrecheck false
local notation "α0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)

variable (M : BulkSelection (A.offer c0 B T)) {δ u τ β : Rat} {pair L : Nat}
local notation "width" => (Program.pathRailWidth N w K l r D₀ pair (thinLoad N L) (thinLoad N L))
local notation "Charge" => (pathFreshScale c a)
local notation "linkRate" => (priorLinkRate u C₀)

set_option maxHeartbeats 4000000 in
include prices in
theorem prior_actual_arrival_budget
    (ζ0 : 0≤M.ζ) (τ0 : 0<τ)
    (rows : PathWidths N w K l D₀ (prepMask w K N) A.bound A.X.columnCap r pair L τ)
    {factor σ η : Rat} (factor0 : 0≤factor) (wide : thinFactor (τ/4) factor τ≤L) (wider : L≤w)
    (badCut : pathBadCutoff w K σ≤N)
    (σ1 : σ≤1) (τs : τ≤σ) (bs : β≤σ) (ds : δ≤σ) (ps : π≤σ) (zs : M.ζ≤σ) (us : linkRate≤σ)
    (budget : pathArrivalSlope (primaryMax c) α C₀ ρ Λ Charge*σ≤η) :
    ∀ f : Edge N,A.priorPairDetCharge s c0 stock cut fine B T l0 M (δ:=δ) (e:=A.Z.loss) (u:=linkRate) f+
      ((N:Rat)^2*τ+2*driftBill N width w Charge (ρ⁻¹*α) C₀ β)+
      (N:Rat)^2*(skeletonFee N w (ρ⁻¹*α)+τ+τ)+(N:Rat)*((N:Rat)*τ)≤(N:Rat)^2*η := by
  intro f
  let V := (N:Rat)
  have vv : 0<V := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have v2 := Rat.pow_nonneg (n:=2) (Rat.le_of_lt vv)
  have H0 := Rat.le_trans (by decide : (0:Rat)≤1) (primary_floor_ranges c0).2.2.2.2.2.2
  have a0 := Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1
  have C0 : 0≤C₀ := Rat.add_nonneg (by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))
  have Λ0 : 0≤Λ := Rat.add_nonneg H0 (Rat.mul_nonneg (Rat.le_of_lt (primary_floor_ranges c0).2.2.2.2.1)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
  have old := path_old_width_inverse τ0 factor0 wide wider
  have unit : V⁻¹≤τ := by simpa only [Rat.div_def,Rat.one_mul] using rows.unit
  have ed := Rat.mul_le_mul_of_nonneg_left τs v2
  have xx := Rat.mul_le_mul_of_nonneg_left (rat_add_le
    (rat_add_le (Rat.le_refl (a:=skeletonFee N w (ρ⁻¹*α))) τs) τs) v2
  have yy := rat_add_le ed (Rat.le_refl (a:=2*driftBill N width w Charge (ρ⁻¹*α) C₀ β))
  have small := A.prior_pair_det_rate s c0 stock cut fine B T prices l0 M (δ:=δ) (u:=linkRate) A.Z.loss_pos ζ0 f
  have bad := A.prior_bad_ratio (show 0<σ by grind only) badCut
  have bad0 := ratio_nonneg Rat.natCast_nonneg (Nat.succ_pos _ : 0<N) (A:=(A.J.badGuests.length:Rat))
  have core := path_all_arrival_budget (v:=N) (d:=width) (w:=w) (charge:=Charge)
    (Nat.succ_pos _) H0 a0 C0 pos Λ0 bad0 zs σ1 ds (Rat.le_trans A.frame.tape.loss ps) ps us bad
    (Rat.le_trans rows.rail τs) (Rat.le_trans old τs) (Rat.le_trans unit τs) bs small budget
  have tail : (N:Rat)*((N:Rat)*τ)=(N:Rat)^2*τ := by grind only
  rw [tail]
  exact Rat.le_trans (rat_add_le (rat_add_le (rat_add_le (Rat.le_refl (a:=_)) yy) xx) ed) core

end BHPT.AtomPrep.Parity.PathOpening
