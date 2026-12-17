module
public import BHPT.TerminalOrdinaryWatched

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState
variable {v g K n w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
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

private theorem provisionalCell_degree_book (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).book false =
      (settledMenu T t scale protect r run reach empty gfar home rad a false).provisional := by
  unfold provisionalCell settledMenu BulkMenu.installPermissions BulkMenu.provisional
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      let L' := (congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L
      L'.book false=(congrArg (fun S => BulkMenu S (T.colors.bulkPaint t scale protect)) eq).mp
        (L.book false) := by
    subst S; rfl
  exact aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))

variable {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)

private noncomputable abbrev scoreBoard :=
  provisionalPressureBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win

private noncomputable abbrev scoreProgram := settledProgram T t scale protect r run reach empty gfar home rad false

theorem settled_program_degree_eq :
    (scoreBoard T t scale protect r run reach empty gfar home rad cost D₀ b α α1 rate cap thin st σ δ e ε μ win).program =
      (scoreProgram T t scale protect r run reach empty gfar home rad).preactivation := by
  exact congrArg BulkProgram.mk (funext (provisionalCell_degree_book T t scale protect r run reach empty gfar home rad))



theorem settled_degree_from_watch {η err : Rat} {k : Nat} (y : Fin v)
    (within : ∀ i,(F i).order≤v) :
    let H := scoreBoard T t scale protect r run reach empty gfar home rad cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let S := scoreProgram T t scale protect r run reach empty gfar home rad
    (complete : PaidOrdinaryAtoms (settledTable (R:=R) run reach)) →
    H.Earlier → H.Sparse → U.SmallCapture H.radius k H.label →
    (∀ i,(H.degreeReport i y).Banked err) →
    Box ((Binary.count (complete.choices.flatMap AtomChoice.edges) (fun f => backupTouches f y):Rat) -
      ((H.contacts y:Rat)+(BulkProgram.ordinaryDegreeWatch H.job y).mean
        (S.preactivation.live st σ) (S.preactivation.normalized st σ))) (η*(v:Rat)) →
    H.degreeFloor err η k y≤(Binary.count (complete.choices.flatMap AtomChoice.edges) (fun f => backupTouches f y):Rat) := by
  intro H S complete earlier sparse capture credit h
  have eq := settled_program_degree_eq T t scale protect r run reach empty gfar home rad cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  change H.program=S.preactivation at eq
  rw [←eq] at h
  exact H.provisional_degree_bill earlier cost within y credit sparse J.same capture _ h

end BHPT.AtomPrep.AtomDecomposition.Expansion
