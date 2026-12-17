module
public import BHPT.TerminalPhysicalDebit
public import BHPT.TerminalPhysicalStock
public import BHPT.TerminalNativePressureTransfer

@[expose] public section

/-! # Signed physical pressure on the settled leaf-parent board

A single upper comparison with respect to the common color table
is sufficient. In particular the two orientations of primary arrival
are not required to obey separate unsigned tests. -/

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun TipBook.Tape
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub) (rad : r≤P.cur.S.radius)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ err : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)
    (I : D.Installed v) (fit : Fits n F) (guests : g≤2*v)
    {Z r₀} (old : ActualHubAllocation X.hub (X.actualPinPool Z r₀))
    (bal : A.cur.todoBalance W) {c₀ a pair hostCap load : Nat} (terms : DegreeTerms D v c₀ p)
    (ready : P.ShortReady X.hub r pair hostCap load)
    (initial : ∀ z,A.cur.measuredWeight (nonhubDegrees D) [z]≤a*v)
    (pass : ∀ t∈run.nonhubMenu bal terms,t.fail P hist=false)
    (param : BulkBoard.EdgePrecision w v K (a+loadMultiple c₀) (hostCap+load)
      α C.jointFloor μ C.ε δ e ε err)

private theorem margin (C : SColorScale) :
    C.ε≤C.ε/(C.stock-C.leaf+C.ε) := by
  let x := C.stock-C.leaf+C.ε
  have a := C.term0
  have b := C.stock_le
  have c := C.leaf_le
  have d := C.ε0
  have x0 : 0<x := by unfold x;grind
  have x1 : x≤1 := by unfold x;grind
  apply Rat.le_of_mul_le_mul_right _ x0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt x0)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left x1 (Rat.le_of_lt d))
    (by rw [Rat.mul_one];exact Rat.le_refl)

private theorem debit_and_compensation {A x y e b r s : Rat}
    (base : A*y≤s*(1-r)) (positive : 0≤s) (margin : e≤r)
    (comp : A*(x-y)≤s*(e/2)) (debit : b≤s*(e/2)) :
    A*x+b≤s := by
  have h := Rat.mul_le_mul_of_nonneg_left margin positive
  grind

include I fit guests old ready initial pass param in
theorem settled_physical_bill :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    ∀ f : Edge v,
      edgeFactor H.paint st σ H.ink.ordinaryEdge f.low f.high*
        (H.physicalMeasure f-2*(normalCount (J:=J) R:Rat)*T.colors.ideal f.low f.high)
          ≤(v:Rat)^2*(C.ε/2) →
      H.balance f (H.paired err f)≤(v:Rat)^2 := by
  intro H f comp
  rw [H.physical_measure_exact]
  have base := T.leading_physical_headroom I fit old t scale protect st σ f
  have pay := H.physical_debit_measured run reach bal terms cost guests rfl ready initial pass param f
  exact debit_and_compensation base (Rat.pow_nonneg Rat.natCast_nonneg) (margin C) comp pay

include I fit guests old ready initial pass param in
/-- Apply the signed estimate on that same run to the actual settled
probabilities. No per-edge debit or separate physical budget remains
as an input. The signed leading comparison itself is still needed. -/
theorem settled_pressure_of_signed_physical (within : ∀ i,(F i).order≤v) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    (∀ a,(S.menu a).LocalAdmitted st σ)→
    (∀ i y,(H.census i y _ H.plain_coeffs).Banked err)→
    (∀ i y z,y≠z→(H.inner i y z).Banked err)→
    (∀ i y,H.room err i y≤(v:Rat))→
    (∀ f : Edge v,edgeFactor H.paint st σ H.ink.ordinaryEdge f.low f.high*
        (H.physicalMeasure f-2*(normalCount (J:=J) R:Rat)*T.colors.ideal f.low f.high)
          ≤(v:Rat)^2*(C.ε/2)) →
    (∀ i y,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atSlot st σ i y).sum≤1) ∧
    (∀ f,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atPhysical st σ f).sum≤1) := by
  intro H S ad slots pairs slotBudget signed
  exact settled_pressure_from_banked T t scale protect r run reach empty gfar home rad
    J.v0 cost within D₀ b α α1 rate cap thin st σ δ e ε μ err win ad slots pairs slotBudget
      (fun f => settled_physical_bill T t scale protect r run reach empty gfar home rad cost
        D₀ b α α1 rate cap thin st σ δ e ε μ err win I fit guests old bal terms ready
          initial pass param f (signed f))

end BHPT.AtomPrep.AtomDecomposition.Expansion
