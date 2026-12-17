module
public import BHPT.PathCaseAPriorPaid
public import BHPT.PathCaseAPriorCalibration

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun BulkSnapshot TerminalMoments

variable {v g K w n A₀ c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) {R : D.Expansion} {L L' : Fin g→Nat}
    (cost : D.Costed w v L) (base : U.Costed w v L') (dom : D.Recrop U)
    (G : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    {floor C s : Rat} (S : BulkSnapshot G.paint P G.ink.ordinaryEdge s C floor)
    {d H : Rat} {V : LoadProfile v} (J : RosterJointBook X.hub n A₀ d H V)
    (O : BulkHubOffer G.paint X.hub) (M : BulkSelection O) {r : Nat} {Z : List (Fin v)}
    (same : O.mask=X.actualPinPool Z r)

/-- Both prior source bills are paid by the very same earlier pin
injection, on the same initial original anchor state. The caller
provides registered reads, not a source or predecessor estimate. -/
theorem path_prior_paid_calibrated
    (H0 : 0≤H) (few : g≤2*v) (prof : O.profile=J.pin.O)
    (status : G.status=BulkGauge.state G.paint M.d M.k M.ω) (tape : G.tape=M.σ)
    (fee : U.Modest R.primaryWeight (24*v))
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    {δ e : Rat} (δ0 : 0≤δ) (e0 : 0≤e) (e1 : e≤1) (δ1 : δ≤1)
    (z0 : 0≤M.ζ)
    (a B τ : Rat) (a0 : 0<a) (τ0 : 0<τ)
    (calibration : X.PathPriorCalibration O M a C floor H B δ e τ Q)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (readWide : ∀ u∈X.wideColumns fee O Q low D₀ degree tag,
      u.Read G.paint M.d M.k M.ω M.σ δ e)
    (readSpine : ∀ y b,(X.spineColumn P y S base dom R cost modest b).Read G.paint M.d M.k M.ω M.σ δ e)
    (cap : floor≤1)
    (norm : ∀ h : X.HostHub,anchorSum (O.profile h.val.site)=(v:Rat))
    (gateTime : priceLimit 4 24 48 τ (C^3)≤v)
    (readLink : ∀ y h,P.staticSlot h.val.guest y=true → S.tested cap y M h δ e)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    (pin : ∀ a∈X.originalPrimaryPinAlarms R cost dom price calibration.logs (M.namedStock same) calibration.width_pos,a.signal q=false)
    (gate : ∀ a∈X.plainGateAlarms base dom (S.bounded (BulkGauge.state G.paint M.d M.k M.ω) M.σ)
      R cost (M.namedStock same) direct τ0 gateTime,a.signal q=false)
    (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (pair capN : Nat)
    (massC jC : Nat)
    (wideGuard : ∀ y,D₀*(1+(oldNeighbors M.old y).length+(PinColumnGuard.skeletonRows M.sk y).length+
      (D₀+1)^M.radius+M.Z.length*D₀)≤2^(massC*(v.log2.log2+1)^jC))
    (wideCut : pathDegreeSparseCutoff massC jC (48*H) (a/2000)≤v)
    (mEdge oldCap skCap cG jG : Nat)
    (old : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤oldCap)
    (skeleton : ∀ i,(M.sk i).length≤skCap)
    (edge : ∀ y,anchorReject (P.queryEdge y)≤mEdge)
    (edgeCap : mEdge≤oldCap)
    (linkSpace : M.guardCap D₀ oldCap skCap+oldCap≤2^(cG*(v.log2.log2+1)^jG))
    (linkCut : pathDegreeSparseCutoff cG jG ((floor⁻¹+1)*H) (priorLinkRate a C/2)≤v)
    (directSparse : X.gateWidth*mEdge≤2^(massC*(v.log2.log2+1)^jC))
    (directCut : pathDegreeSparseCutoff massC jC (24*C^3) (a/800)≤v) :
    let start := X.chargedAnchors ((M.namedStock same).allocation paid) r pair capN
    X.PathPriorReceipts G J start P a := by
  exact X.path_prior_paid_actual cost base dom G P S J O M same H0 few prof status tape fee modest Q low D₀ degree tag
    δ0 e0 e1 δ1 z0 (natCeil (3+96*B)) (priorChordWidth a B) (priorChordHorizon a)
    calibration.width_pos calibration.horizon_pos calibration.cap calibration.tilt calibration.room
    price calibration.logs direct readWide readSpine cap norm (priorLinkRate a C) a τ calibration.eps_pos a0 τ0 gateTime
    readLink paid pin gate order pair capN massC jC calibration.inflate_le_one calibration.chord calibration.wideDebt
    calibration.inflate calibration.wideRound wideGuard wideCut mEdge oldCap skCap cG jG old skeleton edge edgeCap linkSpace
    calibration.linkThin linkCut calibration.directPrecision directSparse directCut

end BHPT.AtomPrep.AtomDecomposition.Scaffold
