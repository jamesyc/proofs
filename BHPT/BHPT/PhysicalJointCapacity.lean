module
public import BHPT.PhysicalNativeCapacity
public import BHPT.SolWeightedPinGate
public import BHPT.SolStaticAnchorLoss

@[expose] public section

/-! Obtain both resource caps directly from the actual ordered-pin and
anchor catalogs. Neither the injection nor any of its quantitative
consequences are input data; additional receipts remain available for
the two terminal reports on this exact outcome. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    {offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub}

local notation "gsize" => skeletonPerGuest v w K
local notation "sWidth" => (gsize+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "oldWidth" => (X.columnCap*gsize)
local notation "eWidth" => (oldWidth+1)

/-- The link cap is already purchased on the same injection.  Expose it
on request, leaving existing consumers' unweighted receipts unchanged. -/
def PinExtras {Z : List (Fin v)} {R₀ : Nat} (Y : FrozenHubCopies X.hub (X.actualPinPool Z R₀))
    (q : List (List Y.Copy)) (extra : List (PinSample.Alarm Y.stock)) : Option Nat→Prop
  | none => ∀ a∈extra,a.signal q=false
  | some c => (∀ a∈extra,a.signal q=false) ∧
    ∀ y,PinSample.fibreSum ((Y.fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q≤
      loadMultiple c*v

theorem pin_extras_of_paid {Z : List (Fin v)} {R₀ : Nat}
    {Y : FrozenHubCopies X.hub (X.actualPinPool Z R₀)}
    {q : List (List Y.Copy)} {extra : List (PinSample.Alarm Y.stock)} {c : Nat}
    (request : Bool) (pass : ∀ a∈extra,a.signal q=false)
    (pin : ∀ y,PinSample.fibreSum ((Y.fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q≤
      loadMultiple c*v) :
    S.PinExtras X Y q extra (if request then some c else none) := by
  cases request
  · exact pass
  · exact ⟨pass,pin⟩

theorem pin_extras_tail {Z : List (Fin v)} {R₀ : Nat}
    {Y : FrozenHubCopies X.hub (X.actualPinPool Z R₀)}
    {q : List (List Y.Copy)} {extra before : List (PinSample.Alarm Y.stock)} {c : Option Nat}
    (pass : S.PinExtras X Y q (before++extra) c) :
    S.PinExtras X Y q extra c := by
  cases c with
  | none => exact fun a h=>pass a (List.mem_append_right _ h)
  | some c => exact ⟨fun a h=>pass.1 a (List.mem_append_right _ h),pass.2⟩

theorem pin_extras_head {Z : List (Fin v)} {R₀ : Nat}
    {Y : FrozenHubCopies X.hub (X.actualPinPool Z R₀)}
    {q : List (List Y.Copy)} {extra before : List (PinSample.Alarm Y.stock)} {c : Option Nat}
    (pass : S.PinExtras X Y q (before++extra) c) :
    ∀ a∈before,a.signal q=false := by
  cases c with
  | none => exact fun a h=>pass a (List.mem_append_left _ h)
  | some c => exact fun a h=>pass.1 a (List.mem_append_left _ h)

set_option maxHeartbeats 2000000 in
theorem joint_capacity {L L' : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (rows : ∀ q∈nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {Y₀ : List (Fin v)} {exp : Nat} (mask : offer.mask=X.actualPinPool Y₀ r)
    {z C₀ bill : Rat} (ready : S.uncut.Ready L' w v (exp+5) z C₀) (bill0 : 0≤bill)
    (small : PinFill.base v J.a J.M≤1/4)
    {Q : Nat} (low : ∀ h : X.HostHub,v≤Q*h.val.pins)
    (old : M.old=X.skeletonEdges) (occ : M.sk=X.occupied)
    (z0 : 0≤M.ζ)
    (price : M.limit Q (M.guardCap D₀ oldWidth gsize) (3*((D₀+1)^r+(b+2*(D₀+1)^r)))
      α C.jointFloor J.M e δ (PinFill.cost v J.a J.M)≤bill)
    (V : BulkSeed.Tests R v) (plain : ∀ y,(fun _ _=>1)∈V y)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀) (zpos : 0<z)
    {s₀ κ a : Rat}
    (snapshot : BulkSnapshot (T.colors.bulkPaint t scale protect) (T.actualAnchor t scale protect)
      SColorScale.ink.ordinaryEdge s₀ κ a) {k : Nat} {u : Fin v}
    (seen : snapshot.Heard (hubIncidence (rosterHome X.hub)) k u
      (J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap) K α δ e (BulkGauge.state _ M.d M.k M.ω) M.σ)
    {β : Rat} (fee : threeError v κ δ e sWidth eWidth≤β)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (l0 : 0<l) (K0 : w≤K)
    {pair hostCap load c₀ : Nat} (radius : X.bound.radius=r)
    (afford : (8+loadMultiple c₀)*v≤w*(hostCap+load))
    (charge : topCut w K v+1≤load)
    (rk : 2*k≤r) (pair0 : 0<pair) (cap0 : 0<hostCap)
    (middle : rowLoss v (railWidth v w K l r D₀ pair hostCap load) κ β≤(v:Rat)/2)
    (β0 : 0≤β) (e0 : 0≤e) (δ0 : 0≤δ) (hcap : a≤1)
    (sc : AnchorScale w K v) (fit : Fits n F)
    (terms : DegreeTerms (S.result crop) v c₀ (2*κ^4/(v:Rat)))
    (wide : ∀ y,(V y).length+1≤v^exp)
    {err : Rat} (err0 : 0<err) (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (reg : let paint := T.colors.bulkPaint t scale protect
      ∀ Z∈InteriorProbe.menu (X.scaffoldPalette.ground X.hub r) paint SColorScale.ink
        J.seat (S.sound crop) ready.fits (T.colors.ink_supply t scale protect _) C.joint_floor.1 J.v0,
        Z.Read paint M.d M.k M.ω M.σ δ e)
    (read : let G:=X.scaffoldPalette.ground X.hub r
      let modest := modest_short ready.original ready.nohub ready.fits [.direct] (by decide)
      ∀ col∈X.physicalColumns J G SColorScale.ink (T.actualAnchor t scale protect) snapshot
        (T.colors.ink_supply t scale protect G) C.joint_floor.1 cost ready.original J.same
        (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate offer Q (fun h mem=>low ⟨h,mem⟩) D₀ cap modest hcap,
        col.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {η τ τ₀ τ₁ τ₂ : Rat} (η0 : 0≤η) (τ0 : 0<τ) (τ2 : 0<τ₂)
    (phys : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ (C.jointFloor⁻¹*α))≤v)
    (direct : nativeSignedCutoff 4 τ₂ (BulkPulse.levy 24 48 (2*(C.jointFloor⁻¹*α*κ^3)))≤v)
    (room : (v:Rat)^2*(3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat C.jointFloor)*e)+
      12*J.M*(v:Rat)*((J.a*D₀:Nat):Rat) + (v:Rat)^2*η ≤ C.jointFloor*((v:Rat)^2*(C.ε/2)))
    (fits : X.totalDebit J offer M Q (M.guardCap D₀ oldWidth gsize) eWidth α C.jointFloor a κ δ e β τ₀ τ₁ τ₂ w
      (railWidth v w K l r D₀ pair hostCap load) c₀ D₀ ≤ (v:Rat)^2*η-(v:Rat)*((v:Rat)*τ))
    (aligned : C.ε≤C.κ)
    (calibrate : let p := 2*κ^4/(v:Rat)
      let D := railWidth v w K l r D₀ pair hostCap load
      let tol := signedToll v D sWidth eWidth D₀ b r κ α δ e p z bill err
      BulkBoard.EdgePrecision w v K (8+loadMultiple c₀+loadMultiple c₀) (hostCap+load)
        α C.jointFloor μ C.ε δ e ε tol)
    (pinCut : FrozenHubCopies.sparseCut 4 (5*K) (K*c₀) τ₀ (C.jointFloor⁻¹*α)≤v)
    (gateCut : priceLimit 4 24 48 τ₁ (2*(C.jointFloor⁻¹*α*κ^3))≤v)
    (pin0 : 0<τ₀) (gate0 : 0<τ₁)
    (e1 : e≤1) (δ1 : δ≤1)
    (mark : 3+2*(B.scale*offer.upper)≤(c₀:Rat))
    (hw : w≤(max 2 v.log2)^2)
    (tag : Fin 5)
    (readDegree : ∀ u∈S.degreeColumns X fit J.order offer Q (fun h mem=>low ⟨h,mem⟩) D₀ cap tag,
      u.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    (readLink : ∀ u∈S.weightedLinkColumns X offer Q (fun h mem=>low ⟨h,mem⟩) D₀ cap tag,
      u.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    (incoming : Fin v→Nat) (uPin : Rat) (eps : 0<uPin)
    (gap : ∀ y,0<incoming y→(incoming y:Rat)+uPin*(v:Rat)≤
      (M.namedStock mask).fixedDrift (fun _ _=>1) y)
    (ret : ((PinSample.retentionScale (2*(D₀+1)) uPin*dyadicOrder v (exp+5):Nat):Rat)≤uPin*(v:Rat)/2)
    (extra : List (PinSample.Alarm (M.namedStock mask).stock))
    (budget : (extra.map PinSample.Alarm.cost).sum<5/32) (request : Bool := false) :
    let W := M.namedStock mask
    ∃ q, ∃ paid : PinSample.Joint W.stock q,
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    (nativePinSeed T t scale protect r st M.σ).Passed X W V v z C₀ paid ∧
    (∀ y,incoming y≤(W.allocation paid).incomingDegree y) ∧
    S.PinExtras X W q extra (if request then some c₀ else none) ∧
    (∀ y x,
        let test := TipBook.protectedSurvey (D:=S.result crop) W.keep y x (fun _=>1)
          (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
        W.fixedDrift (J.pinMarkWeight W.keep x) y-uPin*(v:Rat)-1<
          J.route.pinned (W.allocation paid) test.q) ∧
    (∀ h j,∃ k∈nativeHubSelectedCopies W.bank W.n W.d W.keep W.tape h.val,
        (W.allocation paid).assigned h j=W.copyName k) ∧
    let O := (M.namedStock mask).allocation paid
    let A := S.freshStart crop X O pair hostCap
    let P := T.actualAnchor t scale protect
    let p := 2*κ^4/(v:Rat)
    ∃ run : NativeAnchorRun (S.sound crop) p A A.cur.todo,
      run.Consistent (fun Y=>Y.ShortReady X.hub r pair hostCap load) (fun Y i h row=>
        row.tags=(aux P).tags st M.σ ∧
        row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)) ∧
      ∀ other : List run.Alarm,(other.map Alarm.cost).sum<11/16→
      ∃ Y hist,∃ hit : run.Reaches Y hist,∃ far : Y.cur.GuestFar,∃ home : Y.cur.S.fixedHubs=X.hub,
      ∃ rad : r≤Y.cur.S.radius,
      let empty := S.fresh_empty crop X O pair hostCap
      let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
        cost D₀ b α α1 rate cap thin st M.σ δ e ε μ win
      let U := settledProgram T t scale protect r run hit empty far home rad false
      Y.ShortReady X.hub r pair hostCap load ∧
      (∀ a∈other,a.fail Y hist=false) ∧
      (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈V y→
        Box ((G.census i y f ok).update S.uncut run hist) err) ∧
      (∀ a backup,(settledMenu T t scale protect r run hit empty far home rad a backup).LocalAdmitted st M.σ) ∧
      (∀ i y,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atSlot st M.σ i y).sum≤1) ∧
      (∀ f,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atPhysical st M.σ f).sum≤1) := by
  intro W
  let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
  let P := T.actualAnchor t scale protect
  let G := X.scaffoldPalette.ground X.hub r
  let seed := nativePinSeed T t scale protect r st M.σ
  have degree (h : HubPlacement v g) (_ : h∈X.hub) : (oldNeighbors M.old h.site).length≤oldWidth := by
    rw [old]
    exact X.physical_skeleton_degree _ S.uncut_skeleton_small h.site
  have skel (i) : (M.sk i).length≤gsize := by
    rw [occ,Scaffold.occupied,List.length_map]
    exact S.uncut_skeleton_small i
  have v2 : 2≤v := Nat.le_trans (Nat.le_mul_of_pos_right 2 terms.positive) terms.few
  have simple := S.paired_price l0 ready.few ready.pos sc ready.fits
  obtain ⟨q,paid,passed,retained,passedExtra,pin,protectedMarks,ids,bank,initial⟩ :=
    S.take_all_with_links X offer Q (fun h m=>low ⟨h,m⟩) D₀ cap tag M mask J G SColorScale.ink
      (T.colors.ink_supply t scale protect G) C.joint_floor.1
      (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate simple cost l0 (fun _=>rfl)
      pin0 pinCut fit ready.positive (Nat.lt_of_lt_of_le ready.positive K0)
      history bills chron skelLedger sc terms.large terms.positive e0 e1 δ1 mark readDegree
      seed V (ρ:=C.ρ) ready v2 (fun y=>Nat.le_of_succ_le (wide y)) zpos incoming uPin eps gap ret
      _ (snapshot.bounded st M.σ) gate0 gateCut ready.few hw readLink extra budget
  let O := W.allocation paid
  let A := S.freshStart crop X O pair hostCap
  have empty := S.fresh_empty crop X O pair hostCap
  have keep := S.fresh_preserves crop X O pair hostCap
  let raw := T.colors.anchorPaint t scale protect (TipBook.Tape.guestOpen X) (fun _=>true) (J.law none).first
  have rejection (i) : anchorReject (P.staticSlot i)≤sWidth := by
    apply Nat.le_trans (T.actual_anchor_slot_loss t scale protect i)
    apply Nat.add_le_add_right
    rw [Scaffold.occupied,List.length_map]
    exact S.uncut_skeleton_small i
  exact ⟨q,paid,passed,retained,S.pin_extras_of_paid X request passedExtra pin,protectedMarks,ids,
    S.native_capacity crop X T t scale protect r D₀ b α α1 rate cap thin cost M δ e ε μ win
      profile rows mask ready bill0 small low degree skel z0 price paid V plain passed feeOne feeTwo
      (Rat.le_of_lt zpos) snapshot seen rejection
      (S.uncut_static_edge_loss X raw (fun _=>rfl)) fee history bills chron skelLedger l0 K0 radius
      pin afford charge rk pair0 cap0 middle β0 e0 δ0 hcap sc fit terms wide err0 large
      (initial crop A.cur empty keep) reg read η0 τ0 τ2 phys direct (bank A empty keep)
      room fits aligned calibrate⟩

end BHPT.AtomPrep.Decomp.Stage
