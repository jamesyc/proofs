module
public import BHPT.PhysicalThreeRows

@[expose] public section

/-! End-to-end pressure on the actual physical board. The anchor alarms,
slot and physical columns, and all three-neighbor tests refer to the
very same recorded paint and native anchor run. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Binary PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun TipBook.Tape BulkSnapshot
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
    (A₀ : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub) (M : BulkSelection A₀)
    (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ δ e ε μ)
    (within : ∀ i,(F i).order≤v)
    (reg : let paint := T.colors.bulkPaint t scale protect
      ∀ Z∈InteriorProbe.menu (X.scaffoldPalette.ground X.hub r) paint SColorScale.ink
        J.seat good within (T.colors.ink_supply t scale protect _) C.joint_floor.1 J.v0,
        Z.Read paint M.d M.k M.ω M.σ δ e)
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
    (pass : let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
      ∀ a∈T.physicalMenu t scale protect r run bal cost α1 rate st M.σ terms price τ0 large,
        a.fail P hist=false)
    (param : BulkBoard.EdgePrecision w v K (a+loadMultiple c₀) (hostCap+load)
      α C.jointFloor μ C.ε δ e ε err)

variable (L₀ : NativeAnchorPaint v g 5) {s κ a₀ : Rat} {ink : Fin 5}
    (H : BulkSnapshot (T.colors.bulkPaint t scale protect) L₀ ink s κ a₀)
    (same : A₀.mask=X.actualPinPool Z r₀) (owner : A₀.profile=J.book.pin.O) (ζ0 : 0≤M.ζ)
    (shape : L₀.base=(J.law none).first)
    (δ0 : 0≤δ) (w0 : 0<w) (hcap : a₀≤1)
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    {t₀ : Nat} {L' : Fin g→Nat} (base : U.Costed t₀ v L')
    (orig : ∀ i,(D i).old=(U i).old) (modest : U.Modest (U.tariff [.direct]) (24*v))
    (paired : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {d₀ : Nat} (hostdegree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤d₀)
    (g₀ b₀ : Nat)
    (guard : ∀ h∈X.hub,(guardTargets X.hub M.old M.sk M.Z M.radius h).length≤g₀)
    (ban : ∀ z,(directBan L₀ z).length≤b₀)
    (read : let Q:=X.scaffoldPalette.ground X.hub r
      ∀ l∈X.physicalColumns J Q SColorScale.ink L₀ H (T.colors.ink_supply t scale protect Q)
        C.joint_floor.1 cost base J.same (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate A₀ q low
        D₀ cap modest hcap,l.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {j k R₀ d₁ : Nat} {p₀ : Rat} {writers : List (BulkWriter v p₀)} {u : Fin v}
    (seen : H.Heard (hubIncidence (rosterHome X.hub)) R₀ u writers K α δ e
      (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ)
    (slot : ∀ i,anchorReject (L₀.staticSlot i)≤j)
    (edge : ∀ x,anchorReject (L₀.queryEdge x)≤k)
    {β : Rat} (β0 : 0≤β) (fee : threeError v κ δ e j k≤β)
    (middle : rowLoss v d₁ κ β≤(v:Rat)/2)
    {τ₀ τ₁ τ₂ : Rat} (τ2 : 0<τ₂)
    (large₂ : nativeSignedCutoff 4 τ₂ (BulkPulse.levy 24 48 (2*(C.jointFloor⁻¹*α*κ^3)))≤v)
    (pred : let Q := X.scaffoldPalette.ground X.hub r
      let B' := T.colors.bulkPaint t scale protect
      let st := BulkGauge.state B' M.d M.k M.ω
      ∀ m∈J.seat.predecessorMenu Q B' SColorScale.ink st M.σ run bal cost base J.same
        (T.colors.ink_supply t scale protect Q) C.joint_floor.1
        (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate _ (H.bounded st M.σ) R₀ paired τ2 large₂,
        m.fail P hist=false)
    (bank : let Q := X.scaffoldPalette.ground X.hub r
      let B' := T.colors.bulkPaint t scale protect
      let st := BulkGauge.state B' M.d M.k M.ω
      ∀ f : Edge v,J.seat.pairBank Q B' SColorScale.ink st M.σ A ((aux L₀).tags st M.σ) f≤
        J.seat.oldEstimate Q B' SColorScale.ink st M.σ ((aux L₀).tags st M.σ) X (M.namedStock same) f +
        (v:Rat)^2*(Decomp.Stage.skeletonFee v w (C.jointFloor⁻¹*α)+τ₀+τ₁))
    (fits : X.totalDebit J A₀ M q g₀ b₀ α C.jointFloor a₀ κ δ e β τ₀ τ₁ τ₂ w d₁ c₀ d₀ ≤
        (v:Rat)^2*η-(v:Rat)*((v:Rat)*τ))

include reg e0 room η0 I fit guests old ready initial pass param owner ζ0 shape δ0 w0 paired
    orig hostdegree guard ban read seen slot edge β0 fee middle pred bank fits in
theorem settled_pressure_of_exposures :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    let G := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st M.σ δ e ε μ win
    (∀ i,G.Rails R₀ pair hostCap load d₁ i)→
    G.Posted L₀ pair hostCap load run→
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    (∀ a,(S.menu a).LocalAdmitted st M.σ)→
    (∀ i y,(G.census i y _ G.plain_coeffs).Banked err)→
    (∀ i y z,y≠z→(G.inner i y z).Banked err)→
    (∀ i y,G.room err i y≤(v:Rat))→
    (∀ i y,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atSlot st M.σ i y).sum≤1) ∧
    (∀ f,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atPhysical st M.σ f).sum≤1) := by
  intro st G path post S ad slots pairs slotBudget
  refine settled_pressure_of_mean T t scale protect r run reach empty gfar home rad cost
    D₀ b α α1 rate cap thin M.d M.k M.ω M.σ δ e ε μ win within reg e0 η room τ η0 τ0
      ?_ err I fit guests old bal terms ready initial price large pass param ad slots pairs slotBudget
  have norm : anchorSum L₀.base=(v:Rat) := by rw [shape]; exact (J.law none).first_sum
  have full := seen.three_rows G (r':=R₀) (Nat.le_refl _) rfl rfl rfl norm slot edge fee
  dsimp only
  intro f clear
  let Q := X.scaffoldPalette.ground X.hub r
  exact Rat.le_trans (X.compensator_paid J Q SColorScale.ink L₀ H
    (T.colors.ink_supply t scale protect Q) C.joint_floor.1 cost base J.same
    (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate A₀ M same q low D₀ cap modest hcap
    owner ζ0 orig shape paired hostdegree e0 δ0 read g₀ b₀ guard ban A bank run bal G
    post reach empty rfl rfl rfl rfl rfl rfl rfl w0 guests path full middle β0 price terms
    τ2 large₂ pred f clear) fits

end BHPT.AtomPrep.AtomDecomposition.Expansion
