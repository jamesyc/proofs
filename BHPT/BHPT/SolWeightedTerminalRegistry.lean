module
public import BHPT.SolDirectionCatalogue
public import BHPT.SolOrdinaryMarkedCatalogues

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (slots : Fin g×Fin v→Bool) (physical : Graph v)

noncomputable def weightedTerminalSurveys : List (Survey D v) :=
  ((List.finRange v).flatMap fun y => (List.finRange v).map fun z =>
    Survey.direction T a0 a1 slots y z)++
  ((List.finRange g).flatMap fun i => (List.finRange v).map fun z =>
    Survey.slot T a0 a1 physical i z)

theorem weighted_terminal_survey_count :
    (T.weightedTerminalSurveys a0 a1 slots physical).length≤v*v+g*v := by
  unfold weightedTerminalSurveys
  rw [List.length_append]
  apply Nat.add_le_add
  · apply Nat.le_trans (flatMap_length_bound _ _ v (fun _ _=>?_))
    all_goals simp only [List.length_map,List.length_finRange,Nat.le_refl]
  · apply Nat.le_trans (flatMap_length_bound _ _ v (fun _ _=>?_))
    all_goals simp only [List.length_map,List.length_finRange,Nat.le_refl]

theorem weighted_direction_survey_mem (y z : Fin v) :
    Survey.direction T a0 a1 slots y z∈T.weightedTerminalSurveys a0 a1 slots physical :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨y,List.mem_finRange _,
    List.mem_map_of_mem (List.mem_finRange _)⟩)

theorem weighted_slot_survey_mem (i : Fin g) (z : Fin v) :
    Survey.slot T a0 a1 physical i z∈T.weightedTerminalSurveys a0 a1 slots physical :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_map_of_mem (List.mem_finRange _)⟩)

/-- Enrollment occurs after the raw paint becomes known, but before
the joint pin selection and anchor history. The raw graph and slot
mask may affect the coefficient; no installed identifier may. -/
noncomputable def weightedTerminalCensus : BulkSeed.Tests R v :=
  fun y => (T.weightedTerminalSurveys a0 a1 slots physical).map
    fun E=>fun j x=>J.route.atomPart R E.q j x y

theorem weighted_terminal_census_count (y : Fin v) :
    (T.weightedTerminalCensus a0 a1 slots physical y).length≤v*v+g*v := by
  unfold weightedTerminalCensus
  rw [List.length_map]
  exact T.weighted_terminal_survey_count a0 a1 slots physical

theorem weighted_terminal_census_mem {c : Nat} (P : BulkBoard R v c) (y : Fin v)
    (E : Survey D v) (h : E∈T.weightedTerminalSurveys a0 a1 slots physical) :
    E.coeff P J.route y∈T.weightedTerminalCensus a0 a1 slots physical y :=
  List.mem_map_of_mem h

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Coins Nibble PinColor PinMerge Binary TerminalMoments FamilyAnchorState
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
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "raw" => rawTerminalSlots paint st σ 1
local notation "geo" => rawTerminalGraph paint st σ 1
local notation "catalogue" => T.weightedTerminalSurveys a0 a1 raw geo
local notation "watch" => settledSurveyWatch T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win

noncomputable def settledWeightedWatches : List (BulkWatch (settledTable (R:=R) run reach)) :=
  (catalogue).map watch

theorem settled_weighted_watch_count :
    (settledWeightedWatches T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1).length≤v*v+g*v := by
  unfold settledWeightedWatches
  rw [List.length_map]
  exact T.weighted_terminal_survey_count a0 a1 raw geo

theorem settled_weighted_watch_meter (k : Rat) (k1 : 1≤k) :
    ∀ W∈settledWeightedWatches T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1,
      BulkMeter (settledTable (R:=R) run reach) k W := by
  intro w m
  obtain ⟨E,_,rfl⟩ := List.mem_map.mp m
  exact settled_survey_watch_meter T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win E k1

end BHPT.AtomPrep.AtomDecomposition.Expansion
