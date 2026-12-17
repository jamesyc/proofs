module
public import BHPT.TerminalPhysicalInterior
public import BHPT.TerminalNativePressureTransfer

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

private theorem cell_law (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).source=J.seat.law a := by
  unfold provisionalCell
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      ((congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L).source=L.source := by
    subst S
    rfl
  exact aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))

private theorem before_law (S Z : SeatPlan R v) (p : S.p=Z.p) (law : S.law=Z.law) : S=Z := by
  cases S
  cases Z
  simp only at p law
  subst_vars
  rfl

variable {L : Fin g→Nat} (cost : D.Costed w N L) (D₀ b : Nat)
    (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.colors.bulkPaint t scale protect) keep)→Bool)
    (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω) σ δ e ε μ)

theorem native_before_interior :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω)
      σ δ e ε μ win
    H.before=J.seat :=
  before_law _ _ rfl (funext (cell_law T t scale protect r run reach empty gfar home rad))

/-- The exact native branch uses the pre-anchor seats in the
pre-registered two-slot column, then reads the very same color tape
on the settled physical board. -/
theorem native_interior_read (fresh : D.Sound) (within : ∀ i,(F i).order≤v)
    (f : Edge v)
    (reg : let paint := T.colors.bulkPaint t scale protect
      ∀ Z∈InteriorProbe.menu (X.scaffoldPalette.ground X.hub r) paint SColorScale.ink
        J.seat fresh within (T.colors.ink_supply t scale protect _) C.joint_floor.1 J.v0,
        Z.Read paint d keep ω σ δ e)
    (e0 : 0≤e) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω)
      σ δ e ε μ win
    ((List.finRange g).map fun i=>H.interiorMeasure i f.low f.high/((v:Rat)^2)).sum≤
      ((List.finRange g).map fun i=>J.seat.interiorLoad i f.low f.high/((v:Rat)^2)).sum+
        (3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat C.jointFloor)*e) := by
  intro H
  let Q := X.scaffoldPalette.ground X.hub r
  let paint := T.colors.bulkPaint t scale protect
  let supply := T.colors.ink_supply t scale protect Q
  have Qeq : H.ground=Q := rfl
  have Heq : H.before=J.seat := native_before_interior T t scale protect r run reach empty gfar
    home rad cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  have h := InteriorProbe.upper Q paint SColorScale.ink J.seat f.low f.high _
    (InteriorProbe.amplitude_nonneg J.seat C.jointFloor C.joint_floor.1 J.v0)
    (InteriorProbe.coefficient Q paint SColorScale.ink J.seat f.low f.high fresh within supply C.joint_floor.1)
    supply C.joint_floor.1 fresh within d keep ω σ δ e e0
    (reg _ (InteriorProbe.menu_mem Q paint SColorScale.ink J.seat f.low f.high fresh within supply
      C.joint_floor.1 J.v0))
  have row (i : Fin g) : InteriorProbe.weight Q J.seat f.low f.high i*
      BulkGauge.active paint (InteriorProbe.ports Q SColorScale.ink f.low f.high i)
        (BulkGauge.state paint d keep ω) σ=H.interiorMeasure i f.low f.high/((v:Rat)^2) := by
    have q := H.interior_actual_row f.low f.high i
    rw [Qeq,Heq] at q
    exact q
  rw [List.map_congr_left (fun i _ => row i)] at h
  exact h

end BHPT.AtomPrep.AtomDecomposition.Expansion
