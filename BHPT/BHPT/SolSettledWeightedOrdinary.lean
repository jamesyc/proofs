module
public import BHPT.SolWeightedTerminalRegistry
public import BHPT.SolSlotCatalogue
public import BHPT.SolMeasuredSurveyReceipt

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary TerminalMoments
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.colors.bulkPaint t scale protect) keep)→Bool)
    (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω) σ δ e ε μ)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "st" => BulkGauge.state paint d keep ω
local notation "G" => provisionalPressureBoard T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win
local notation "S" => settledProgram T t scale protect r run reach empty gfar home rad false
local notation "suite" => settledWeightedWatches T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1
local notation "raw" => rawTerminalSlots paint st σ 1
local notation "geo" => rawTerminalGraph paint st σ 1
local notation "allSurveys" => T.weightedTerminalSurveys a0 a1 raw geo

set_option maxHeartbeats 2500000 in
theorem settled_weighted_ordinary
    {η err toll : Rat} (Q : PaidOrdinaryAtoms (settledTable (R:=R) run reach))
    (ad : ∀ j,((S).menu j).LocalAdmitted st σ)
    (matched : ∀ W∈suite,Box (W.cost Q.choices-W.mean ((S).live st σ) ((S).normalized st σ)) (η*(v:Rat)))
    (bank : ∀ i y (f : (G).Field Rat),∀ ok : (G).coefficients f,
      f∈T.weightedTerminalCensus a0 a1 raw geo y→((G).census i y f ok).Banked err)
    (V : Survey D v) (inV : V∈allSurveys)
    (forecastDebt : Rat) (forecast : Box (V.forecast G J.route-V.paper G J.route)
      (((v:Rat)*(v:Rat))*forecastDebt))
    (invoice : V.invoice G J.route err≤toll*((v:Rat)*(v:Rat))) :
    Box (J.route.matched R (settledInstalled run reach) Q V.q-J.atomGoal V.f)
      ((η+forecastDebt+toll)*(v:Rat)) := by
  let W := settledSurveyWatch T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win V
  have mem : W∈suite := List.mem_map_of_mem inV
  have measured := settled_survey_watch_receipt T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win V Q ad (matched W mem)
  have book : (G).before=J.seat :=
    native_before_interior T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  exact J.measured_survey_from_print G V book rfl cost (settledInstalled run reach) Q measured
    (fun z _=>bank z.1 z.2 _ _ (T.weighted_terminal_census_mem a0 a1 raw geo G z.2 V inV))
    forecast invoice

end BHPT.AtomPrep.AtomDecomposition.Expansion
