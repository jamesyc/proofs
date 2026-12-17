module
public import BHPT.PhysicalDegreeCharge

@[expose] public section

/-! Literal G→H transfer on one installed, matched and paid frame,
with no synthetic residual density hypothesis or empirical input
besides the actual observations of the fixed joint draw. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary TerminalMoments
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {Z : List (Fin v)} {r' : Nat}
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r'))
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v (X.oldSlots O) (X.oldEdges O)} {W : List (Fin g)}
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


open BulkBoard Decomp
local notation "G" => (provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win)

private theorem sub_le_sub_fee {a b c : Rat} (h : b≤c) : a-c≤a-b := by grind

set_option maxHeartbeats 3200000 in
theorem settled_residual_degree (within : ∀ i,(F i).order≤v) (amp gain : Nat)
    (gain0 : 0<gain) (bound : α≤(amp:Rat))
    (size : 3*gain*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v)
    {η toll : Rat} {k : Nat}
    (complete : PaidOrdinaryAtoms (settledTable (R:=R) run reach))
    (census : ∀ i y,((G).degreeReport i y).Banked toll)
    (capture : U.SmallCapture (G).radius k (G).label)
    (color : ∀ y,(G).uncoloredDegree y-(G).degreeErase y-((v:Rat)*(v:Rat))*
        (3*δ+(6*α/C.jointFloor)*e)≤(G).incidentPlan y)
    (paid : ∀ y,Box ((count (complete.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat)-
        (((G).contacts y:Rat)+(BulkProgram.ordinaryDegreeWatch (G).job y).mean
          ((G).program.live st σ) ((G).program.normalized st σ))) (η*(v:Rat)))
    (fee : Rat) (source : ∀ y,(G).sourcePlan (fun _=>1) y/(v:Rat)-fee≤(G).primaryCount y)
    (sat : totalEdges F=hostBudget n) (guests : g≤2*v)
    (w0 : 0<w) {i j pair load : Nat}
    (param : EdgePrecision w v K i j α C.jointFloor μ C.ε δ e ε toll)
    (status : P.ShortReady X.hub r pair load load)
    (keep : X.extendsOld O P.cur.label)
    (s : Nat) (small : ∀ i,(U i).skeleton.length≤s)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)
    (profile : offer.profile=J.book.pin.O)
    (uPin : Rat) (inc : ∀ y,offer.incomingTarget uPin y≤O.incomingDegree y)
    (printed : ∀ y,C.leaf*anchorSum (T.colors.ideal y)-TerminalDegreeProbe.fee C v δ e≤
      ((rawTerminalGraph (T.colors.bulkPaint t scale protect) st σ 1).degree y:Rat))
    (budget : Nat)
    (enough : residualFee g v w J.a D₀ (X.columnCap*s) load k gain α δ e η fee uPin C ≤ (budget:Rat))
    (y : Fin v) :
    (Leaf.paidResidual ((settledInstalled run reach).layout.frame (R.pay complete))).degree y ≤
      (rawTerminalGraph (T.colors.bulkPaint t scale protect) st σ 1).degree y + budget := by
  have obs := settled_measured_lower T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win within amp gain gain0 bound size complete
    census capture color paid fee source y
  have estimate := T.lower_ordinary_degree O P sat (reach.length_done run).2 status s small
    cost w0 guests (G) y _ _ obs
  have dec := (G).degree_debit_uniform cost param k y
  have priced := Rat.mul_le_mul_of_nonneg_right dec
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))
  have measured :
      ((v-1:Nat):Rat)*(v:Rat)⁻¹*((C.stock-C.leaf)*anchorSum (T.colors.ideal y)) -
      matchedFee g v w J.a D₀ (X.columnCap*s) load k gain α δ e η fee C≤
        (count ((R.pay complete).choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat) := by
    have perm := (R.rows_edges complete.choices).filter (fun f=>backupTouches f y)
    have eQ : count ((R.pay complete).choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y) =
        count (complete.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y) := perm.length_eq
    rw [eQ]
    apply Rat.le_trans _ estimate
    apply sub_le_sub_fee
    unfold matchedFee
    apply Rat.add_le_add_left.mpr
    apply Rat.add_le_add_right.mpr
    exact Rat.add_le_add_left.mpr priced
  have pin := Rat.le_trans (offer.incoming_target_price uPin y) (Rat.natCast_le_natCast.mpr (inc y))
  unfold BulkHubOffer.incomingIdeal at pin
  rw [profile] at pin
  have phys : idealPinDegree X.hub J.book.pin.O y - 3*uPin*(v:Rat) ≤
      ((hostPinLoad X.hub y+O.incomingDegree y:Nat):Rat) := by
    unfold idealPinDegree
    rw [Rat.natCast_add]
    grind only
  exact residual_upper_joined X O (settledInstalled run reach) J.same.anchors keep (R.pay complete) _
    T.colors J.order J.v0 J.n0 J.book T.stock_exact y _ _ _ budget phys measured (printed y) enough

end BHPT.AtomPrep.AtomDecomposition.Expansion
