module
public import BHPT.PathProgramPairPortfolio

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
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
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
local notation "tapePairs" => (A.priorPhysicalPairColumns s c0 stock cut fine B T prices l0 lv)
local notation "V0" => (Nat.succ_pos _)
set_option quotPrecheck false
local notation "α0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)
local notation "cap" => (hubArrivalCap N D₀ α ρ)
local notation "cap0" => (hub_cap_nonneg D₀ V0 α0 pos)
local notation "inside" => (A.deck.batch.orders s)
local notation "geo" => (A.prior_geometry s l0 lv)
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

variable (M : BulkSelection (A.offer c0 B T)) {δ e u : Rat} (e0 : 0≤e)
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
local notation "pinToll" => (A.X.pinPaintToll (A:=Offer) preGround ink Seat D₀ A.incidence cap cap0 small δ e)
local notation "out" => ((M.namedStock rfl) : FrozenHubCopies A.X.hub
  (A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius))

noncomputable def priorPairDetCharge (f : Edge N) : Rat :=
  M.ζ*(Seat).pairTarget f+(1+M.ζ)*(2*(A.J.badGuests.length:Rat)*(N:Rat)*(primaryMax c*α))+
   (N:Rat)^2*(pinToll f.low f.high+pinToll f.high f.low+2*(3*δ+(g:Rat)*(2*primaryCap)*e)+
     oldToll C₀ α ρ δ e u)

set_option maxHeartbeats 1800000 in
include e0 in
theorem prior_pair_paid_projection (ζ0 : 0≤M.ζ) (u0 : 0≤u) (f : Edge N)
    (on : f.low∉(preGround).banned (.inl f.high))
    (read : ∀ z∈tapePairs,z.Read Paint M.d M.k M.ω M.σ δ e)
    (link : ∀ z,∀ h : A.X.HostHub,(AP).staticSlot h.val.guest z=true→
      (S).tested hcap z M h δ e ∧ (S).fee hcap z M h (primaryMax c) δ e≤u) :
    (Seat).oldEstimate preGround Paint ink st M.σ ((aux (AP)).tags st M.σ) A.X (out) f-
      (Seat).pairTarget f≤A.priorPairDetCharge s c0 stock cut fine B T l0 M (δ:=δ) (e:=e) (u:=u) f := by
  have h := (primary_floor_ranges c0).2.2.2.2
  have β0 : 0<primaryMin c/2 := Rat.mul_pos h.1 (Rat.inv_pos.mpr (by decide))
  have β1 : primaryMin c/2≤1 := by have := h.2.1; simp only [Rat.div_def]; grind only
  have m1 : 1≤Λ := by have := h.2.2;grind only
  have law : ∀ a,(Seat).law a=(A.tiltBook c0 cut s stock fine).cutLaw _ β0 β1 m1 (A.R.pinType A.X a) := fun _=>rfl
  classical
  have physical := A.X.path_edge_receipts Seat preGround ink AP S sup pos cutCost baseCost (crop).recrop
    α0 rate Offer M D₀ A.frame.low D₀ A.incidence (geo).2.1 V0 inside joint0 jointCap hcap
    (fun z hz=>read z (List.mem_append_left _ hz)) f on
  exact A.X.path_paid_projection_to_target Seat preGround ink AP S sup pos cutCost baseCost (crop).recrop
    α0 rate M rfl D₀ A.incidence cap cap0 small (geo).2.1 (geo).2.2.2.2 inside
    (fun _=>rfl) (geo).1 A.J (A.tiltBook c0 cut s stock fine) β0 β1 m1 A.regular law rfl rfl
    (by have := h.2.2;grind only) ζ0 e0 hcap u0 link primaryCap primary0 coeff f physical.1 physical.2

end BHPT.AtomPrep.Parity.PathOpening
