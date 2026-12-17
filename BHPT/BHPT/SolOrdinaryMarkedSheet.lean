module
public import BHPT.SolMarkedNativeSampler
public import BHPT.TerminalMarkScaffold
public import BHPT.TerminalMarkInvoice

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    (J : TipBook R A n) (T : SColorTargets B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

/-- The diagonal of (J) needs exactly one protected reserve bit.
Its coefficient is the literal indicator for an original ordinary
marked parent, with no dependence on a selected pin or later atom. -/
noncomputable def ordinaryWitnessColumn (y z : Fin v) (away : z≠y) : MarkedSlotColumn v g 5 :=
  J.ordinaryMarkedColumn (T.bulkPaint t scale protect) y z away SColorScale.ink.ordinarySlot
    (fun _=>1) (C.κ/20) (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))
    (ordinary_color_floor T t scale protect y) (fun _=>⟨by decide,Rat.le_refl⟩)

noncomputable def ordinaryWitnessSheet : List (ExtraTapeRows v g 5) :=
  (List.finRange v).flatMap fun y =>
    (((List.finRange v).filter fun z => decide (z≠y)).attach).map fun z =>
      (J.ordinaryWitnessColumn T t scale protect y z.val (of_decide_eq_true ((List.mem_filter (p:=fun x : Fin v => decide (x≠y))).mp z.property).2)).tapeRows

theorem ordinary_witness_mem {y z : Fin v} (away : z≠y) :
    (J.ordinaryWitnessColumn T t scale protect y z away).tapeRows∈
      J.ordinaryWitnessSheet T t scale protect := by
  unfold ordinaryWitnessSheet
  apply List.mem_flatMap.mpr
  refine ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨⟨z,?_⟩,List.mem_attach _ _,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_finRange z,decide_eq_true away⟩

theorem ordinary_witness_count : (J.ordinaryWitnessSheet T t scale protect).length≤v*v := by
  unfold ordinaryWitnessSheet
  apply Nat.le_trans (flatMap_length_bound _ _ v (fun y _ => ?_))
  · simp only [List.length_finRange,Nat.le_refl]
  rw [List.length_map,List.length_attach]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_finRange,Nat.le_refl])

theorem ordinary_witness_sheet_fit (d D₀ : Nat) (guests : g≤2*v)
    (named : B.named (rosterHome A.hub))
    (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (large : bulkReadAmplifier 1 5 D₀ t d*(2*markedSlotNormalizer C)≤sampleScale v) :
    let P := T.bulkPaint t scale protect
    ∀ V∈J.ordinaryWitnessSheet T t scale protect,
      VerifiedReadBudget (allNativePorts v g) (V.outer P) (sampleScale v) ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) t)
        (V.middle P d k) (sampleScale v)) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
        (V.late P d k ω) (sampleScale v)) := by
  intro P V m
  unfold ordinaryWitnessSheet at m
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact J.s_marked_slot_budget T t d D₀ scale protect y z.val
    (of_decide_eq_true ((List.mem_filter (p:=fun x : Fin v => decide (x≠y))).mp z.property).2) (fun _=>1)
    (fun _=>⟨by decide,Rat.le_refl⟩) guests (rosterHome A.hub) named (rosterIncidence A.hub)
    (roster_incidence_coverage A.hub) degree large

variable (P : BulkBoard R v 5)

noncomputable def ordinaryWitnessWatches (k : BulkKeep v g) (ρ : Rat) : List (BulkWatch P.job) :=
  (List.finRange v).flatMap fun y => ((List.finRange v).filter fun z=>decide (z≠y)).map fun z =>
    (protectedSurvey (D:=D) k y z (fun _=>1) (fun _=>⟨by decide,Rat.le_refl⟩) ρ).watch P J.route

theorem ordinary_witness_watch_mem (k : BulkKeep v g) (ρ : Rat) {y z : Fin v} (away : z≠y) :
    (protectedSurvey (D:=D) k y z (fun _=>1) (fun _=>⟨by decide,Rat.le_refl⟩) ρ).watch P J.route∈
      J.ordinaryWitnessWatches P k ρ := by
  exact List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map_of_mem
    (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true away⟩)⟩

theorem ordinary_witness_watch_count (k : BulkKeep v g) (ρ : Rat) :
    (J.ordinaryWitnessWatches P k ρ).length≤v*v := by
  apply Nat.le_trans (flatMap_length_bound _ _ v (fun y _ => ?_))
  · simp only [List.length_finRange,Nat.le_refl]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_finRange,Nat.le_refl])

end BHPT.AtomPrep.AtomDecomposition.TipBook
