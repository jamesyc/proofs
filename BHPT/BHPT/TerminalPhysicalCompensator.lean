module
public import BHPT.TerminalPhysicalComparison

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun TipBook.Tape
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

    (τ : Rat) (η0 : 0≤η)
    (mean : let Q := X.scaffoldPalette.ground X.hub r
      let paint := T.colors.bulkPaint t scale protect
      let st := BulkGauge.state paint d keep ω
      ∀ f : Edge v,f.low∉Q.banned (.inl f.high) →
        (v:Rat)*J.seat.pairCompensator Q paint SColorScale.ink st σ run f hist -
          J.seat.pairTarget f ≤ (v:Rat)^2*η-(v:Rat)*τ)
    (noise : let Q := X.scaffoldPalette.ground X.hub r
      let paint := T.colors.bulkPaint t scale protect
      let st := BulkGauge.state paint d keep ω
      ∀ f : Edge v, J.seat.pairNoise Q paint SColorScale.ink st σ run f hist ≤ τ)

include reg e0 room η0 mean noise in
/-- This single inequality is sufficient on the initial plus predictable
charges, without taking absolute values in either direction. The only
martingale error charged is the one two-host score on this exact run. -/
theorem signed_physical_of_compensator :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    ∀ f : Edge v,edgeFactor H.paint st σ H.ink.ordinaryEdge f.low f.high*
        (H.physicalMeasure f-2*(normalCount (J:=J) R:Rat)*T.colors.ideal f.low f.high)
          ≤(v:Rat)^2*(C.ε/2) := by
  intro st H f
  apply signed_physical_of_pair T t scale protect r run reach empty gfar home rad cost D₀ b α
    α1 rate cap thin d keep ω σ δ e ε μ win within reg e0 η room f
  have seat : H.before=J.seat := native_before_interior T t scale protect r run reach empty gfar
    home rad cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  by_cases blocked : f.low∈H.ground.banned (.inl f.high)
  · rw [H.blocked_arrival_pair f blocked,Rat.mul_zero]
    have nonneg := H.pairPlan_nonneg f
    have paid := Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v))) η0
    grind
  have eq := H.paired_arrivals_reached cost run reach rfl f blocked
  dsimp only at eq
  rw [H.measured_fare_preanchor J.seat seat,H.measured_fare_preanchor J.seat seat] at eq
  change H.arrivalMeasure f.low f.high + H.arrivalMeasure f.high f.low =
    J.seat.pairCompensator H.ground H.paint H.ink st σ run f hist +
    J.seat.pairNoise H.ground H.paint H.ink st σ run f hist at eq
  rw [eq, ←J.seat.pairTarget_agrees H seat f]
  have a : (v:Rat)*J.seat.pairCompensator H.ground H.paint H.ink st σ run f hist -
      J.seat.pairTarget f ≤ (v:Rat)^2*η-(v:Rat)*τ := mean f blocked
  have l : J.seat.pairNoise H.ground H.paint H.ink st σ run f hist ≤ τ := noise f
  have b := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a:=v))
  grind

variable (err : Rat) (I : D.Installed v) (fit : Fits n F) (guests : g≤2*v)
    {Z r₀} (old : ActualHubAllocation X.hub (X.actualPinPool Z r₀))
    (bal : A.cur.todoBalance W) {c₀ a pair hostCap load : Nat} (terms : DegreeTerms D v c₀ p)
    (ready : P.ShortReady X.hub r pair hostCap load)
    (initial : ∀ z,A.cur.measuredWeight (nonhubDegrees D) [z]≤a*v)
    (pass : ∀ t∈run.nonhubMenu bal terms,t.fail P hist=false)
    (param : BulkBoard.EdgePrecision w v K (a+loadMultiple c₀) (hostCap+load)
      α C.jointFloor μ C.ε δ e ε err)

include reg e0 room η0 mean noise I fit guests old ready initial pass param in
theorem settled_pressure_of_compensator :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    (∀ a,(S.menu a).LocalAdmitted st σ)→
    (∀ i y,(H.census i y _ H.plain_coeffs).Banked err)→
    (∀ i y z,y≠z→(H.inner i y z).Banked err)→
    (∀ i y,H.room err i y≤(v:Rat))→
    (∀ i y,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atSlot st σ i y).sum≤1) ∧
    (∀ f,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atPhysical st σ f).sum≤1) := by
  intro st H S ad slots pairs slotBudget
  exact settled_pressure_of_signed_physical T t scale protect r run reach empty gfar home rad cost
    D₀ b α α1 rate cap thin st σ δ e ε μ err win I fit guests old bal terms ready initial pass
      param within ad slots pairs slotBudget
    (signed_physical_of_compensator T t scale protect r run reach empty gfar home rad cost D₀ b α
      α1 rate cap thin d keep ω σ δ e ε μ win within reg e0 η room τ η0 mean noise)

end BHPT.AtomPrep.AtomDecomposition.Expansion
