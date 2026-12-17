module
public import BHPT.SolOrdinaryMarkedPaid
public import BHPT.TerminalOrdinarySettled

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkProgram
open Binary Coins Nibble
variable {v g c j : Nat} {F : Fin j→AtomTemplate v g} {P : BulkPaint v g c}

theorem scored_mean_preactivation (A : BulkProgram F P) (st : BulkStatus v g) (σ : BulkTape v g c)
    (admit : ∀ a,(A.menu a).LocalAdmitted st σ) (L : Stripe v g)
    (q : ScoreTable F) (support : L.holds q) :
    (scored (S:=F) L q).mean (A.live st σ) (A.normalized st σ)=
      (scored (S:=fun a=>beforeActivation (F a)) L q).mean
        (A.preactivation.live st σ) (A.preactivation.normalized st σ) := by
  have support' : L.holds (S:=fun a=>beforeActivation (F a)) q := support
  rw [A.scored_prediction st σ _ _ support,
    A.preactivation.scored_prediction st σ _ _ support']
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change q a x y*(A.menu a).role st σ x y=q a x y*(A.menu a).provisional.role st σ x y
  simp only [BulkMenu.role,(A.menu a).probability_provisional st σ (admit a)]
  rfl

end BHPT.AtomPrep.PinMerge.BulkProgram

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary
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
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)

private noncomputable abbrev scoreBoard :=
  provisionalPressureBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win

/-- The matching test is keyed to the actually installed table.
The same signed coefficients are evaluated at that table's free
roles, rather than assuming that the provisional all-true mask
itself is an installed embedding. -/
noncomputable def settledSurveyWatch (V : Survey D v) :
    BulkWatch (settledTable (R:=R) run reach) :=
  let G := scoreBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  scored V.axis (V.actual G J.route)

theorem settled_survey_watch_meter (V : Survey D v) {M : Rat} (M1 : 1≤M) :
    BulkMeter (settledTable (R:=R) run reach) M
      (settledSurveyWatch T t scale protect r run reach empty gfar home rad
        cost D₀ b α α1 rate cap thin st σ δ e ε μ win V) := by
  let G := scoreBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  unfold settledSurveyWatch
  have h : ∀ a x y,Box (V.actual G J.route a x y) M :=
    fun a x y=>(V.bound G J.route a x y).weaken M1
  exact score_tariff _ _ _ (by grind) h

set_option maxHeartbeats 2500000 in
theorem settled_survey_watch_receipt (V : Survey D v)
    {η : Rat} (Q : PaidOrdinaryAtoms (settledTable (R:=R) run reach)) :
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    let G := scoreBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let watch := settledSurveyWatch T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win V
    (∀ a,(S.menu a).LocalAdmitted st σ) →
    Box (watch.cost Q.choices-watch.mean (S.live st σ) (S.normalized st σ)) (η*(v:Rat)) →
    Box (J.route.matched R (settledInstalled run reach) Q V.q-G.scorePrice (V.actual G J.route))
      (η*(v:Rat)) := by
  intro S G watch ad seen
  have sup : V.axis.holds (S:=settledTable (R:=R) run reach) (V.actual G J.route) :=
    V.active G J.route
  have observed : watch.cost Q.choices=J.route.matched R (settledInstalled run reach) Q V.q :=
    scored_collected (S:=settledTable (R:=R) run reach) V.axis (V.actual G J.route) sup Q
  have ref := S.scored_mean_preactivation st σ ad V.axis (V.actual G J.route) sup
  have eq : G.program=S.preactivation :=
    settled_program_degree_eq T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  rw [←eq] at ref
  have ref' : watch.mean (S.live st σ) (S.normalized st σ)=G.watchMean G.noChanges
      (G.scoreWatch V.axis (V.actual G J.route)) := by
    rw [BulkBoard.watchMean,G.basic]
    exact ref
  rw [G.score_mean V.axis (V.actual G J.route) (V.active G J.route)] at ref'
  rwa [observed,ref'] at seen

end BHPT.AtomPrep.AtomDecomposition.Expansion
