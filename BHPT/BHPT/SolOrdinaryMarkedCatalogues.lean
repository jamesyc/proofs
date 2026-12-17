module
public import BHPT.SolSettledOrdinaryJ

@[expose] public section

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

private def diagonalSurvey (keep : BulkKeep v g) (y z : Fin v) :=
  TipBook.protectedSurvey (D:=D) keep y z (fun _=>1) (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ

/-- The signed column is determined by old parent IDs and the chosen
keep tape. Its coefficient has no dependence on the later anchor history. -/
noncomputable def nativeMarkedCensus (keep : BulkKeep v g) : BulkSeed.Tests R v :=
  fun y => ((List.finRange v).filter fun z => decide (z≠y)).map fun z =>
    fun a x=>J.route.atomPart R (diagonalSurvey (C:=C) (D:=D) keep y z).q a x y

theorem native_marked_census_mem (keep : BulkKeep v g) (y z : Fin v) (away : z≠y) :
    let G := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    (diagonalSurvey (C:=C) (D:=D) keep y z).coeff G J.route y∈nativeMarkedCensus (C:=C) (J:=J) keep y :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true away⟩)

theorem native_marked_census_length (keep : BulkKeep v g) (y : Fin v) :
    (nativeMarkedCensus (C:=C) (J:=J) keep y).length≤v := by
  unfold nativeMarkedCensus
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_finRange,Nat.le_refl])

include J in
noncomputable def settledMarkedWatches (keep : BulkKeep v g) : List (BulkWatch (settledTable (R:=R) run reach)) :=
  (List.finRange v).flatMap fun y => ((List.finRange v).filter fun z=>decide (z≠y)).map fun z =>
    settledSurveyWatch T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win (diagonalSurvey (C:=C) (D:=D) keep y z)

theorem settled_marked_watch_mem (keep : BulkKeep v g) (y z : Fin v) (away : z≠y) :
    settledSurveyWatch T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win (diagonalSurvey (C:=C) (D:=D) keep y z)∈
        settledMarkedWatches T t scale protect r run reach empty gfar home rad
          cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep :=
  List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map_of_mem
    (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true away⟩)⟩

theorem settled_marked_watch_length (keep : BulkKeep v g) :
    (settledMarkedWatches T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep).length≤v*v := by
  unfold settledMarkedWatches
  apply Nat.le_trans (flatMap_length_bound _ _ v (fun y _ => ?_))
  · simp only [List.length_finRange,Nat.le_refl]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_finRange,Nat.le_refl])

theorem settled_marked_watch_meter (keep : BulkKeep v g) {M : Rat} (M1 : 1≤M) :
    ∀ W∈settledMarkedWatches T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep,
    BulkMeter (settledTable (R:=R) run reach) M W := by
  intro W m
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact settled_survey_watch_meter T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win _ M1

end BHPT.AtomPrep.AtomDecomposition.Expansion
