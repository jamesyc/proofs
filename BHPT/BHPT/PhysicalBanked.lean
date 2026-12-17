module
public import BHPT.PhysicalActualPrice

@[expose] public section

/-! Both live directed-edge and plain slot reports have the same
three-exposure assembly with zero skeleton debit. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition PinSample BulkSnapshot Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : (S.result crop).Sound}
    {A P : NativeAnchorState (S.result crop) v O E}
    (run : NativeAnchorRun good p A A.cur.todo)
    {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    {offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub}

theorem physical_banked {L L' : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (rows : ∀ q∈nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {Y₀ : List (Fin v)} {r₀ exp : Nat} (mask : offer.mask=X.actualPinPool Y₀ r₀)
    {z C₀ bill : Rat} (ready : S.uncut.Ready L' w v exp z C₀) (bill0 : 0≤bill)
    (small : PinFill.base v J.a J.M≤1/4)
    {Q D₁ s : Nat} (low : ∀ h : X.HostHub,v≤Q*h.val.pins)
    (degree : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤D₁)
    (skel : ∀ j,(M.sk j).length≤s)
    (z0 : 0≤M.ζ)
    (price : M.limit Q (M.guardCap D₀ D₁ s) (3*((D₀+1)^r+(b+2*(D₀+1)^r)))
      α C.jointFloor J.M e δ (PinFill.cost v J.a J.M)≤bill)
    {q : List (List (M.namedStock mask).Copy)} (paid : Joint (M.namedStock mask).stock q)
    (V : BulkSeed.Tests R v) (plain : ∀ y,(fun _ _=>1)∈V y)
    (passed : (nativePinSeed T t scale protect r (BulkGauge.state _ M.d M.k M.ω) M.σ).Passed
      X (M.namedStock mask) V v z C₀ paid)
    (keep : X.extendsOld ((M.namedStock mask).allocation paid) P.cur.label)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀) (zpos : 0≤z)
    {s₀ κ a : Rat}
    (snapshot : BulkSnapshot (T.colors.bulkPaint t scale protect) (T.actualAnchor t scale protect)
      SColorScale.ink.ordinaryEdge s₀ κ a) {k j m d : Nat} {u : Fin v}
    (seen : snapshot.Heard (hubIncidence (rosterHome X.hub)) k u
      (J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap) K α δ e (BulkGauge.state _ M.d M.k M.ω) M.σ)
    (slot : ∀ i,anchorReject ((T.actualAnchor t scale protect).staticSlot i)≤j)
    (edge : ∀ x,anchorReject ((T.actualAnchor t scale protect).queryEdge x)≤m)
    {β : Rat} (fee : threeError v κ δ e j m≤β)
    (middle : rowLoss v d κ β≤(v:Rat)/2)
    {pair hostCap load : Nat} {err : Rat}
    (qnonneg : 0≤BulkBoard.quoteCost v κ α δ e d j m ((D₀+1)^r+(b+2*(D₀+1)^r)) p) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
    let toll := 0+(z+6*bill)+(err+6*BulkBoard.quoteCost v κ α δ e d j m ((D₀+1)^r+(b+2*(D₀+1)^r)) p)
    H.Posted (T.actualAnchor t scale protect) pair hostCap load run→
    (∀ i,H.Rails k pair hostCap load d i)→
    (∀ i y,Box ((H.census i y _ H.plain_coeffs).update S.uncut run hist) err)→
    (∀ i y x,Box ((H.inner i y x).update S.uncut run hist) err)→
    (∀ i y,(H.census i y _ H.plain_coeffs).Banked toll) ∧
    (∀ i y x,(H.inner i y x).Banked toll) := by
  intro H toll posted rail slots pairs
  let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
  let W := M.namedStock mask
  have eq := settled_pinSeed_eq T t scale protect r run reached empty gfar home rad
    cost D₀ b α α1 rate cap thin st M.σ δ e ε μ win
  have screened : H.seed.Passed X W V v z C₀ paid :=
    (congrArg (fun S : BulkSeed R v 5 => S.Passed X W V v z C₀ paid) eq).mpr passed
  have debit := settled_pin_debit T t scale protect r D₀ b α α1 rate cap thin offer run reached
    empty gfar home rad cost M δ e ε μ win profile rows mask ready bill0 small low degree skel
      z0 price paid
  have pack (i) (L : BulkReport H i) (peak : L.peak≤C₀)
      (pay : Box (H.pinDeviation X W paid v L) z) (update : Box (L.update S.uncut run hist) err) :
      L.Banked toll := by
    have base := S.native_new_base crop X T t scale protect r D₀ b α α1 rate cap thin run empty reached
      gfar home rad cost st M.σ δ e ε μ win (TipBook.Tape.guestOpen X) (fun _=>true) X.occupied X.skeletonEdges i
    have quotes := actual_prices T t scale protect r D₀ b α α1 rate cap thin run reached empty gfar
      home rad cost st M.σ δ e ε μ win snapshot seen slot edge fee middle i
    exact L.bank_live (by rfl) base (rail i) quotes rfl X (W.allocation paid) run
      A.cur.todo_balanced posted reached ready cost J.same peak keep
      (S.cropped_skeleton_score_banked crop X L v) (debit i L pay) update
      (Rat.add_nonneg zpos (Rat.mul_nonneg (by decide) bill0)) qnonneg
  constructor
  · intro i y
    refine pack i _ ?_ (H.slot_review X W S.uncut_sound J.same (by rfl) ready cost paid screened
      i y H.plain_coeffs (plain y) feeOne) (slots i y)
    change C.jointFloor⁻¹*α^1≤C₀
    rwa [Rat.pow_one]
  · intro i y x
    exact pack i _ feeTwo (H.pair_review X W S.uncut_sound J.same (by rfl) ready cost paid screened
      i y x feeTwo) (pairs i y x)

end BHPT.AtomPrep.Decomp.Stage
