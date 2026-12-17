module
public import BHPT.SolMeasuredOrdinaryMarked
public import BHPT.TerminalPhysicalInteriorNative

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

private noncomputable abbrev witnessBoard :=
  provisionalPressureBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω) σ δ e ε μ win

set_option maxHeartbeats 2500000 in
theorem settled_ordinary_marked_row
    {η err τ pay : Rat} (Q : PaidOrdinaryAtoms (settledTable (R:=R) run reach))
    (y z : Fin v) (away : z≠y)
    (s lo : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (w0 : 0<w) (err0 : 0≤err) (τ0 : 0<τ) (guests : g≤2*v)
    (seen : let paint := T.colors.bulkPaint t scale protect
      ∀ V∈J.ordinaryWitnessSheet T.colors t scale protect,
        GoodRead (allNativePorts v g) paint.keepRate δ keep (V.outer paint) ∧
        GoodRead (planAddresses (bulkPlanSize paint keep) t) (planProb s) δ ω (V.middle paint d keep) ∧
        GoodRead (colorTapeAddresses paint.stock (allNativePorts v g)) (colorTapeProb paint.stock) δ σ
          (V.late paint d keep ω)) :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
    let G := witnessBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    let V := TipBook.protectedSurvey (D:=D) keep y z (fun _=>1) (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
    let W := settledSurveyWatch T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win V
    let mark := J.ordinaryWitnessColumn T.colors t scale protect y z away
    (∀ a,(S.menu a).LocalAdmitted st σ) →
    Box (W.cost Q.choices-W.mean (S.live st σ) (S.normalized st σ)) (η*(v:Rat)) →
    (∀ i,(V.notice G J.route (i,y)).Banked err) →
    ∀ (cap₀ : Nat),U.SmallCapture G.radius cap₀ G.label →
    6*BulkReport.error G+2*G.floor⁻¹*err+2*Survey.singletonSurcharge G/(w:Rat)+
      Survey.singletonTicket G*((2*cap₀:Nat):Rat)/((v:Rat)*(v:Rat))≤pay →
    TipBook.markedClipCutoff X.bound.fixedDegree G.reach X.columnCap (C.κ/20) τ≤v →
    Box (J.route.matched R (settledInstalled run reach) Q V.q-J.atomGoal V.f)
      ((η+(3*δ+(mark.activeCount keep:Rat)*(mark.cap*e))+τ+pay)*(v:Rat)) := by
  intro st G S V W mark ad got bank cap₀ captured room big
  have measured := settled_survey_watch_receipt T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win V Q ad got
  have seenMark := seen _ (J.ordinary_witness_mem T.colors t scale protect away)
  let a := C.κ/20
  have a0 : 0<a := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have center := J.s_ordinary_marked_sample T.colors t d scale protect y z away (fun _=>1)
    (fun _=>⟨by decide,Rat.le_refl⟩) s lo e δ s0 s1 lo0 low e0 gain keep ω σ
    seenMark.1 seenMark.2.1 seenMark.2.2
  have book : G.before=J.seat :=
    native_before_interior T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  have Gthin : G.Sparse := fun x=>Nat.le_trans (thin x) (Nat.le_add_right _ _)
  have floor : ∀ i,a≤(G.paint.stock (guestSlotPort i y)).wanted G.ink.ordinarySlot :=
    TipBook.ordinary_color_floor T.colors t scale protect y
  apply J.measured_ordinary_marked G keep d ω rfl y z away (fun _=>1)
    (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ a a0 floor
    (fun i=>T.colors.exact_color_density t scale protect (guestSlotPort i y) SColorScale.ink.ordinarySlot) book rfl cost (settledInstalled run reach) Q
  · exact measured
  · intro w m
    have eq := (Stripe.at_column y w).mp m
    obtain ⟨i,w⟩ := w
    change w=y at eq
    subst w
    exact bank i
  · exact center
  · exact TipBook.lost_marks_at_cutoff G mark d keep ω J.v0 a τ a0 τ0 rfl rfl rfl big
  · exact V.invoice_column_room G J.route y rfl err pay err0 w0 J.v0 guests cost Gthin J.same captured room

end BHPT.AtomPrep.AtomDecomposition.Expansion
