module
public import BHPT.PathProgramPairProjection
public import BHPT.PathCaseAPairPinCharge
public import BHPT.PathCaseAFiniteArrivalRates

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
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
local notation "cap" => (hubArrivalCap N D₀ α ρ)
local notation "cap0" => (hub_cap_nonneg D₀ V0 α0 pos)
local notation "inside" => (A.deck.batch.orders s)
local notation "hcap" => (prior_floor_small c0 prices)
local notation "small" => (A.X.path_opposite_bound Seat preGround ink sup pos cutCost inside V0 α0 rate Offer D₀ A.frame.low)
local notation "joint0" => (show 0≤2*Λ from Rat.mul_nonneg (by decide : (0:Rat)≤2) (by
    have a := (primary_floor_ranges c0).2.2.2.2.1
    have b := (primary_floor_ranges c0).2.2.2.2.2.2
    grind))
local notation "jointCap" => (fun i x y=>(A.working_caps c0 cut s stock fine i).joint x y)
local notation "primaryCap" => (pathPrimaryCap N (2*Λ) C₀ ρ)
local notation "primary0" => (path_primary_cap0 AP S pos V0 joint0)
local notation "coeff" => (A.X.path_primary_coeff Seat preGround ink AP S sup pos cutCost inside V0 joint0 jointCap)

variable (M : BulkSelection (A.offer c0 B T)) {δ u : Rat}
/-- Actual coefficient budget: both pin orientations have constant
allowances. The only fibre-sensitive remainder is the dyadic rounding
already bounded by PathPinScale.price. -/
def priorPairDetRate (inflate δ e π clip u H Acoef C Rcoef L : Rat) :=
  inflate*(8*L)+(1+inflate)*(2*clip*(H*Acoef))+
   (2*(3*δ+(32*Rcoef⁻¹*H*Acoef)*e+2*π*Acoef)+2*(3*δ+8*L*(C+Rcoef⁻¹)^2*e)+oldToll C Acoef Rcoef δ e u)

private theorem pairTarget_upper_aux {v g k w : Nat} {F : Family g}
    {D : AtomDecomposition F k} {R : D.Expansion} (S₀ : SeatPlan R v)
    {H : Rat} (h0 : 0≤H) {m : Fin g→Nat} (cost : D.Costed w v m)
    (within : ∀ i,(F i).order≤v) (bounded : ∀ a y z,(S₀.law a).joint (y,z)≤2*H)
    (f : Edge v) : S₀.pairTarget f≤(g:Rat)*(v:Rat)*(4*H) := by
  classical
  unfold SeatPlan.pairTarget
  have h4 := Rat.mul_nonneg (by decide : (0:Rat)≤4) h0
  refine Rat.le_trans (b:=((List.finRange D.jobs.length).map (fun _ => 4*H)).sum) ?_ ?_
  · apply rat_sum_map_le
    intro a _
    split
    · have t := bounded a f.low f.high
      have u := bounded a f.high f.low
      unfold BulkBoard.joint
      grind only
    · exact h4
  · have mass := bad_job_mass cost (List.finRange g) (4*H) h4 within
    simp only [List.mem_finRange,ite_true,List.length_finRange] at mass
    exact mass

set_option maxHeartbeats 4000000 in
include prices in
theorem prior_pair_det_rate (e0 : 0≤A.Z.loss) (ζ0 : 0≤M.ζ) (f : Edge N) :
    A.priorPairDetCharge s c0 stock cut fine B T l0 M (δ:=δ) (e:=A.Z.loss) (u:=u) f≤
    (N:Rat)^2*priorPairDetRate M.ζ δ A.Z.loss π ((A.J.badGuests.length:Rat)/(N:Rat)) u
      (primaryMax c) α C₀ ρ Λ := by
  let v := (N:Rat)
  let I := ρ⁻¹
  let H := primaryMax c
  let J := Λ
  have hp : 1≤H := (primary_floor_ranges c0).2.2.2.2.2.2
  have hm : 0≤H := Rat.le_trans (by decide) hp
  have vp : 0<v := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have vn : 0≤v := Rat.le_of_lt vp
  have vi := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have one := Rat.mul_inv_cancel v (Rat.ne_of_gt vp)
  have I0 := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have C0 : 0≤C₀ := Rat.add_nonneg (by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr (PColorTargets.anchor_floor_pos (C:=G))))
  have J0 : 0≤J := by
    have e := (primary_floor_ranges c0).2.2.2.2.1
    change 0≤H+primaryMin c/2
    simp only [Rat.div_def]
    exact Rat.add_nonneg hm (Rat.mul_nonneg (Rat.le_of_lt e) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide))))
  have h := Rat.natCast_le_natCast.mpr s.upper
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  change (g:Rat)≤2*v at h
  have ratio : (g:Rat)/v≤2 :=
    by apply Rat.le_of_mul_le_mul_right _ vp
       rwa [Rat.div_mul_cancel (Rat.ne_of_gt vp)]
  have scale : (Paint).bank.scale*(Offer).upper≤8*H := by
    change B.bank.scale*H≤_
    rw [B.scale]
    exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) hm
  have tick := A.frame.tape.price
  have tether (y z : Fin N) :=
    A.X.path_pin_paint_toll (A:=Offer) Seat preGround ink sup pos cutCost inside (Nat.succ_pos _) α0 rate
      D₀ A.frame.low D₀ A.incidence cap cap0 small y z (δ:=δ) e0
  have g0 : 0≤(g:Rat)/v := ratio_nonneg Rat.natCast_nonneg (Nat.succ_pos _)
  have allowance := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right scale
      g0) α0) (Rat.mul_nonneg (by decide : (0:Rat)≤2) I0)
  have extra := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right ratio α0)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) I0) (Rat.mul_nonneg (by decide : (0:Rat)≤8) hm))
  have rounding := Rat.mul_le_mul_of_nonneg_right tick
    (Rat.mul_nonneg g0 α0)
  have π0 : 0≤π := Rat.le_trans (ratio_nonneg Rat.natCast_nonneg (show 0<2^A.Z.steps from Nat.pow_pos (by decide))) tick
  have re := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right ratio α0) π0
  have toll (y z : Fin N) :
     A.X.pinPaintToll (A:=Offer) preGround ink Seat D₀ A.incidence cap cap0 small δ A.Z.loss y z≤
       3*δ+(32*ρ⁻¹*H*α)*A.Z.loss+2*π*α := by
    refine Rat.le_trans (tether y z) ?_
    unfold hubToll
    apply rat_add_le (rat_add_le Rat.le_refl _) _
    · apply Rat.mul_le_mul_of_nonneg_right _ e0
      exact Rat.le_trans (by grind only) (Rat.le_trans allowance (Rat.le_trans (by grind only) (Rat.le_trans extra (by grind only))))
    · change (1/((2^A.Z.steps:Nat):Rat))*(((D₀:Nat):Rat)*((g:Rat)/v)*α)≤_
      have same : (1/((2^A.Z.steps:Nat):Rat))*(((D₀:Nat):Rat)*((g:Rat)/v)*α)=
          (((D₀:Nat):Rat)/((2^A.Z.steps:Nat):Rat))*((g:Rat)/v*α) := by
        simp only [Rat.div_def]
        grind only
      rw [same]
      exact Rat.le_trans rounding (Rat.le_trans re (by grind only))
  have j := pairTarget_upper_aux Seat J0 cutCost inside (fun a y z=>(A.working_caps c0 cut s stock fine a).joint y z) f
  have jj := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h vn)
    (Rat.mul_nonneg (by decide : (0:Rat)≤4) J0)
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans j jj) ζ0
  have a := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (by decide : (0:Rat)≤2) primary0)
  have norm : 2*v*(2*primaryCap)=8*J*(C₀+I)^2 := by
    change 2*v*(2*(2*J/v*(C₀+I)^2))=_
    calc
      _ = (8*J*(C₀+I)^2)*(v*v⁻¹) := by simp only [Rat.div_def];grind only
      _ = _ := by rw [one,Rat.mul_one]
  have s0 := Rat.mul_le_mul_of_nonneg_right (norm ▸ a) e0
  have f0 := rat_add_le (Rat.le_refl (a:=3*δ)) s0
  have d := Rat.mul_le_mul_of_nonneg_left f0 (by decide : (0:Rat)≤2)
  have combined := rat_add_le (rat_add_le (rat_add_le (toll f.low f.high) (toll f.high f.low)) d) (Rat.le_refl (a:=oldToll C₀ α ρ δ A.Z.loss u))
  have upto := Rat.mul_le_mul_of_nonneg_left combined (Rat.pow_nonneg (n:=2) vn)
  unfold priorPairDetCharge
  apply Rat.le_trans (rat_add_le (rat_add_le z (Rat.le_refl (a:=(1+M.ζ)*(2*(A.J.badGuests.length:Rat)*v*(H*α))))) upto)
  unfold priorPairDetRate
  have clip : v^2*((A.J.badGuests.length:Rat)/v)=(A.J.badGuests.length:Rat)*v := by
    calc
      _ = ((A.J.badGuests.length:Rat)*v)*(v*v⁻¹) := by simp only [Rat.div_def];grind only
      _ = _ := by rw [one,Rat.mul_one]
  conv =>
    rhs
    rw [Rat.mul_add]
    lhs
    rw [Rat.mul_add]
  apply rat_add_le (rat_add_le _ _) _
  · grind only
  · change (1+M.ζ)*(2*(A.J.badGuests.length:Rat)*v*(H*α)) ≤
      v^2*((1+M.ζ)*(2*((A.J.badGuests.length:Rat)/v)*(H*α)))
    calc
      _ = (v^2*((A.J.badGuests.length:Rat)/v))*((1+M.ζ)*2*(H*α)) := by rw [clip];grind only
      _ ≤ _ := by grind only
  · apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg vn)
    grind only


end BHPT.AtomPrep.Parity.PathOpening
