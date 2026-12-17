module
public import BHPT.PathCaseASourceAssembly
public import BHPT.PathCaseAOldGateFinite
public import BHPT.PathCaseAPriorParameters

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun BulkSnapshot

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
theorem path_prior_paid_actual
    (H0 : 0≤H) (few : g≤2*v) (prof : O.profile=J.pin.O)
    (status : G.status=BulkGauge.state G.paint M.d M.k M.ω) (tape : G.tape=M.σ)
    (fee : U.Modest R.primaryWeight (24*v))
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    {δ e : Rat} (δ0 : 0≤δ) (e0 : 0≤e) (e1 : e≤1) (δ1 : δ≤1)
    (z0 : 0≤M.ζ)
    (Q₀ m horizon : Nat) (m0 : 0<m) (s0 : 0<horizon)
    (mark : 3+96*(G.paint.bank.scale*O.upper)≤(Q₀:Rat))
    (tilt : Q₀*horizon≤m) (room : (5*K+1)*(14*m+2)*horizon≤v.log2^2)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v)) (big : 16≤v.log2)
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (readWide : ∀ u∈X.wideColumns fee O Q low D₀ degree tag,
      u.Read G.paint M.d M.k M.ω M.σ δ e)
    (readSpine : ∀ y b,(X.spineColumn P y S base dom R cost modest b).Read G.paint M.d M.k M.ω M.σ δ e)
    (cap : floor≤1)
    (norm : ∀ h : X.HostHub,anchorSum (O.profile h.val.site)=(v:Rat))
    (ε a τ : Rat) (ε0 : 0<ε) (a0 : 0<a) (τ0 : 0<τ)
    (gateTime : priceLimit 4 24 48 τ (C^3)≤v)
    (readLink : ∀ y h,P.staticSlot h.val.guest y=true → S.tested cap y M h δ e)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    (pin : ∀ a∈X.originalPrimaryPinAlarms R cost dom price big (M.namedStock same) m0,a.signal q=false)
    (gate : ∀ a∈X.plainGateAlarms base dom (S.bounded (BulkGauge.state G.paint M.d M.k M.ω) M.σ)
      R cost (M.namedStock same) direct τ0 gateTime,a.signal q=false)
    (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (pair capN : Nat)
    (massC jC : Nat) (z1 : M.ζ≤1)
    (chord : 4000/a≤(horizon:Rat))
    (wideDebt : 3*δ+48*(G.paint.bank.scale*O.upper)*e≤a/2000)
    (inflate : M.ζ*(48*H)≤a/2000)
    (wideRound : ((X.hub.length:Rat)/(v:Rat))*(24*(Q:Rat))/((2^G.paint.rounds:Nat):Rat)≤a/2000)
    (wideGuard : ∀ y,D₀*(1+(oldNeighbors M.old y).length+(PinColumnGuard.skeletonRows M.sk y).length+
      (D₀+1)^M.radius+M.Z.length*D₀)≤2^(massC*(v.log2.log2+1)^jC))
    (wideCut : pathDegreeSparseCutoff massC jC (48*H) (a/2000)≤v)
    (mEdge oldCap skCap cG jG : Nat)
    (old : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤oldCap)
    (skeleton : ∀ i,(M.sk i).length≤skCap)
    (edge : ∀ y,anchorReject (P.queryEdge y)≤mEdge)
    (edgeCap : mEdge≤oldCap)
    (linkSpace : M.guardCap D₀ oldCap skCap+oldCap≤2^(cG*(v.log2.log2+1)^jG))
    (linkThin : 3*δ+floor⁻¹*2*(G.paint.bank.scale*O.upper)*e+
      ((Q:Rat)*floor⁻¹)/((2^G.paint.rounds:Nat):Rat)+M.ζ*(floor⁻¹*H)≤ε/2)
    (linkCut : pathDegreeSparseCutoff cG jG ((floor⁻¹+1)*H) (ε/2)≤v)
    (directPrecision : 6*δ+288*C^4*e+48*(C*C*ε)+τ≤a/800)
    (directSparse : X.gateWidth*mEdge≤2^(massC*(v.log2.log2+1)^jC))
    (directCut : pathDegreeSparseCutoff massC jC (24*C^3) (a/800)≤v) :
    let start := X.chargedAnchors ((M.namedStock same).allocation paid) r pair capN
    X.PathPriorReceipts G J start P a := by
  intro start
  have empty : ∀ i,(start.cur.A i).1=0 := fun _=>rfl
  have stay : X.extendsOld ((M.namedStock same).allocation paid) start.cur.label := fun _ _ _=>rfl
  have profile : ∀ h : X.HostHub,∀ y,Box (O.profile h.val.site y) H := by
    rw [prof]
    exact fun _ _=>J.pin.absolute _ _
  have toll := S.path_old_link_toll_finite cap M H δ e ε H0 ε0 Q low linkThin
    D₀ oldCap skCap cG jG degree old skeleton (fun y=>Nat.le_trans (edge y) edgeCap) linkSpace linkCut
  have link : ∀ y h,P.staticSlot h.val.guest y=true →
      S.tested cap y M h δ e ∧ S.fee cap y M h H δ e≤ε :=
    fun y h ok=>⟨readLink y h ok,toll y h⟩
  constructor
  · intro y
    have bill := X.original_primary_pin_floor R cost dom price big fee O Q low D₀ degree tag M same J
      H0 few prof z0 δ0 e0 e1 δ1 mark readWide m0 s0 tilt room paid pin start empty stay y
    have margin := X.path_pin_fee_finite fee O Q low D₀ M H δ e a H0 a0 z1 horizon s0
      chord wideDebt inflate wideRound massC jC wideGuard wideCut y
    exact Rat.le_trans bill (rat_add_le Rat.le_refl margin)
  · intro y
    have bill := original_old_direct_floor base dom R cost X y S modest cap M same H0 profile norm
      (Rat.le_of_lt ε0) link direct τ0 gateTime paid start empty order stay gate e0 (readSpine y) (edge y)
    have budget := path_predecessor_fee_finite v X.gateWidth mEdge massC jC C δ e ε τ a
      O.order S.rate.C0 a0 directPrecision directSparse directCut
    rw [status,tape]
    grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
