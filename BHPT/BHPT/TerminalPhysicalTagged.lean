module
public import BHPT.TerminalPhysicalPredictable

@[expose] public section

/-! The only new-label dependence left in the physical-edge upper test
is through already paid direct predecessors, never the tested anchor's
own placement or any future label. -/

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot
variable {v g K c w c₀ pair cap b d r : Nat} {F : Family g}
    {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {radius : Nat}
    (Q : BulkGround (rosterHome home) radius) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p α ρ ε : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W) {tr : Trace v} (hit : N.Reaches Z tr)
    (bal : A.cur.todoBalance W)

/-- Unrestricted (F), together with the original realized incoming fare.
Both orientations at a host edge are included before subtracting the ideal. -/
noncomputable def pairTagged (A Z : NativeAnchorState D v O E)
    (T : AnchorTags v g) (f : Edge v) : Rat :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low
  (v:Rat)*(A.cur.realizedFare a f.high+A.cur.realizedFare b f.low) +
    (newBill D (tagFare D Z.cur.label T a f.high)+
     newBill D (tagFare D Z.cur.label T b f.low))

variable (H : BulkBoard R v c) (L : NativeAnchorPaint v g c)
    (seat : H.before=S) (empty : ∀ i,(A.cur.A i).1=0)
    {limit : Fin g→Nat} (cost : D.Costed w v limit) (dom : D.Recrop U)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (terms : DegreeTerms D v c₀ p)
    (path : ∀ i,H.Rails r pair cap b d i)
    (post : H.Posted L pair cap b N)
    (bounded : ((aux L).tags H.status H.tape).Bounded α)
    (full : ∀ i (Y : Trace v),Y.length≤2→FixedQueryGood H.geometry r i Y→
      Box (anchorSum (((aux L).tags H.status H.tape).raw i Y)-(v:Rat)) (ε*(v:Rat)))
    (e0 : 0≤ε)

include bal hit seat cost dom terms price path post bounded full e0 empty in
theorem mean_le_tagged (f : Edge v) :
    (v:Rat)*S.pairCompensator H.ground H.paint H.ink H.status H.tape N f tr ≤
    S.pairTagged H.ground H.paint H.ink H.status H.tape A Z
      ((aux L).tags H.status H.tape) f+
      2*singleLoss v d c₀ α ε (H.floor⁻¹*H.amp) := by
  have m0 : 0≤H.floor⁻¹*H.amp := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr H.bank.positive))
    (Rat.le_trans (by decide) H.window.constant)
  have one (y z) := mean_to_tags H L path bounded full e0 terms.lawful m0 N bal post hit terms.rate
    empty dom price z (H.measuredArrivalFare y z) (H.original_arrival_price dom cost y z)
  have h := rat_add_le (one f.low f.high) (one f.high f.low)
  rw [H.measured_fare_preanchor S seat,H.measured_fare_preanchor S seat] at h
  unfold pairCompensator pairTagged
  dsimp only
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun TipBook.Tape BulkSnapshot
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

variable (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    {L : Fin g→Nat} (cost : D.Costed w v L) (D₀ b : Nat)
    (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.colors.bulkPaint t scale protect) keep)→Bool)
    (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω) σ δ e ε μ)
    (within : ∀ i,(F i).order≤v)
    (reg : let paint := T.colors.bulkPaint t scale protect
      ∀ Z∈InteriorProbe.menu (X.scaffoldPalette.ground X.hub r) paint SColorScale.ink
        J.seat good within (T.colors.ink_supply t scale protect _) C.joint_floor.1 J.v0,
        Z.Read paint d keep ω σ δ e)
    (e0 : 0≤e)
    (η : Rat)
    (room : (v:Rat)^2*(3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat C.jointFloor)*e)+
      12*J.M*(v:Rat)*((J.a*D₀:Nat):Rat) + (v:Rat)^2*η ≤
        C.jointFloor*((v:Rat)^2*(C.ε/2)))

    (τ : Rat) (η0 : 0≤η) (τ0 : 0<τ)

variable (err : Rat) (I : D.Installed v) (fit : Fits n F) (guests : g≤2*v)
    {Z r₀} (old : ActualHubAllocation X.hub (X.actualPinPool Z r₀))
    (bal : A.cur.todoBalance W) {c₀ a pair hostCap load : Nat} (terms : DegreeTerms D v c₀ p)
    (ready : P.ShortReady X.hub r pair hostCap load)
    (initial : ∀ z,A.cur.measuredWeight (nonhubDegrees D) [z]≤a*v)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (large : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ (C.jointFloor⁻¹*α))≤v)
    (pass : let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
      ∀ a∈T.physicalMenu t scale protect r run bal cost α1 rate st σ terms price τ0 large,
        a.fail P hist=false)
    (param : BulkBoard.EdgePrecision w v K (a+loadMultiple c₀) (hostCap+load)
      α C.jointFloor μ C.ε δ e ε err)

include reg e0 room η0 I fit guests old ready initial pass param in
theorem settled_pressure_of_tags (L₀ : NativeAnchorPaint v g 5) {R₀ d₀ : Nat} {κ₀ β : Rat}
    (b0 : 0≤β) :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    (∀ i,H.Rails R₀ pair hostCap load d₀ i)→
    H.Posted L₀ pair hostCap load run→
    ((aux L₀).tags st σ).Bounded κ₀→
    (∀ i (Y : Trace v),Y.length≤2→FixedQueryGood H.geometry R₀ i Y→
      Box (anchorSum (((aux L₀).tags st σ).raw i Y)-(v:Rat)) (β*(v:Rat)))→
    (∀ f : Edge v,f.low∉H.ground.banned (.inl f.high)→
      J.seat.pairTagged H.ground H.paint H.ink st σ A P ((aux L₀).tags st σ) f -
        J.seat.pairTarget f + 2*singleLoss v d₀ c₀ κ₀ β (C.jointFloor⁻¹*α) ≤
          (v:Rat)^2*η-(v:Rat)*((v:Rat)*τ))→
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    (∀ a,(S.menu a).LocalAdmitted st σ)→
    (∀ i y,(H.census i y _ H.plain_coeffs).Banked err)→
    (∀ i y z,y≠z→(H.inner i y z).Banked err)→
    (∀ i y,H.room err i y≤(v:Rat))→
    (∀ i y,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atSlot st σ i y).sum≤1) ∧
    (∀ f,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atPhysical st σ f).sum≤1) := by
  intro st H path post bounded full tags S ad slots pairs slotBudget
  have seat : H.before=J.seat := native_before_interior T t scale protect r run reach empty gfar
    home rad cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  refine settled_pressure_of_mean T t scale protect r run reach empty gfar home rad cost
    D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win within reg e0 η room τ η0 τ0
      ?_ err I fit guests old bal terms ready initial price large pass param ad slots pairs slotBudget
  dsimp only
  intro f live
  have m := J.seat.mean_le_tagged run reach bal H L₀ seat empty cost J.same price terms path
    post bounded full b0 f
  have a := tags f live
  change (v:Rat)*J.seat.pairCompensator H.ground H.paint H.ink H.status H.tape run f hist -
      J.seat.pairTarget f ≤ _
  change J.seat.pairTagged H.ground H.paint H.ink H.status H.tape A P
    ((aux L₀).tags H.status H.tape) f-J.seat.pairTarget f +
      2*singleLoss v d₀ c₀ κ₀ β (H.floor⁻¹*H.amp)≤_ at a
  grind

end BHPT.AtomPrep.AtomDecomposition.Expansion
