module
public import BHPT.TerminalNativePressureTransfer
public import BHPT.TerminalOrdinaryPressure

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkProgram
open Coins Nibble Binary BulkPattern
variable {v g c j K : Nat} {P : BulkPaint v g c} {F : Fin j→AtomTemplate v g}

noncomputable def ordinaryDegreeWatch (F : Fin j→AtomTemplate v g) (y : Fin v) :=
  scored (.column y) (fun a => incidenceValue (F a) y)

noncomputable def ordinaryDegreeMenu (F : Fin j→AtomTemplate v g) (tests : List (BulkWatch F)) :=
  tests++(List.finRange v).map (ordinaryDegreeWatch F)

theorem ordinary_degree_mem (tests : List (BulkWatch F)) (y : Fin v) :
    ordinaryDegreeWatch F y∈ordinaryDegreeMenu F tests :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange y))

theorem ordinary_degree_meter (rank : ∀ a,(F a).free≤K) (C : Rat)
    (Cbound : ((K+1:Nat):Rat)≤C) (y : Fin v) :
    BulkMeter F C (ordinaryDegreeWatch F y) := by
  apply score_tariff
  · exact Rat.le_trans Rat.natCast_nonneg Cbound
  intro a x z
  have edge : ((F a).graph.edges.length:Rat)≤C :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr
      (Nat.le_trans (F a).edgeBound (Nat.succ_le_succ (rank a)))) Cbound
  have bound : (localDegree (F a) x:Rat)≤C :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (List.length_filter_le ..)) edge
  have p : 0≤(localDegree (F a) x:Rat) := Rat.natCast_nonneg
  unfold incidenceValue
  split <;> constructor <;> grind

theorem ordinary_degree_count (order : 2≤v) (d : Nat) (power : 1≤d)
    (tests : List (BulkWatch F)) (enough : tests.length≤v^d) :
    (ordinaryDegreeMenu F tests).length≤v^(d+1) := by
  rw [ordinaryDegreeMenu,List.length_append,List.length_map,List.length_finRange,Nat.pow_succ]
  have v0 : 0<v := by omega
  have q : v≤v^d := by simpa using Nat.pow_le_pow_right v0 power
  have h := Nat.mul_le_mul_left (v^d) order
  omega

theorem ordinary_degree_value (A : PaidOrdinaryAtoms F) (y : Fin v)
    (root : ∀ a,RootedBulk (F a)) (inc : ∀ a,(F a).freeIncident) :
    (ordinaryDegreeWatch F y).cost A.choices +
      (((List.finRange j).map fun a => ((List.finRange (F a).fixed).map fun i =>
        contact (F a) i y).sum).sum:Rat) =
      (count (A.choices.flatMap AtomChoice.edges) (fun f => backupTouches f y):Rat) := by
  have support : (Stripe.column y).holds (fun a => incidenceValue (F a) y) := by
    intro a x z nz
    apply (Stripe.at_column y _).mpr
    apply Classical.byContradiction
    intro q
    exact nz (ite_eq_right q)
  unfold ordinaryDegreeWatch
  rw [scored_collected _ _ support A,measured_incidence,collected,PinColor.cast_sum_nat,List.map_map,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact (tuple_degree (A.pick a) (root a) (inc a) y).symm

theorem ordinary_degree_mean_provisional (A : BulkProgram F P)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    (admit : ∀ a,(A.menu a).LocalAdmitted st σ) (y : Fin v) :
    (ordinaryDegreeWatch F y).mean (A.live st σ) (A.normalized st σ)=
      (ordinaryDegreeWatch (fun a => beforeActivation (F a)) y).mean
        (A.preactivation.live st σ) (A.preactivation.normalized st σ) := by
  have support (G : Fin j→AtomTemplate v g) : (Stripe.column y).holds (fun a => incidenceValue (G a) y) := by
    intro a x z nz
    apply (Stripe.at_column y _).mpr
    apply Classical.byContradiction
    intro q
    exact nz (ite_eq_right q)
  unfold ordinaryDegreeWatch
  rw [A.scored_prediction st σ _ _ (support F),
    A.preactivation.scored_prediction st σ _ _ (support _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change incidenceValue (F a) y x z*(A.menu a).role st σ x z=
    incidenceValue (F a) y x z*(A.menu a).provisional.role st σ x z
  simp only [BulkMenu.role,(A.menu a).probability_provisional st σ (admit a)]
  rfl

end BHPT.AtomPrep.PinMerge.BulkProgram

namespace BHPT.AtomPrep.PinMerge.PublicBulk
open Coins Nibble Binary BulkProgram
variable {v g c j K D b r t d n ℓ G h : Nat} {α ρ ε μ δ e M η : Rat}
  {P : BulkPaint v g c} {F : Fin j→AtomTemplate v g}
  {st : BulkStatus v g} {σ : BulkTape v g c}
  {A : PublicBulk P K D b r α ρ}

/-- One call to the local-admission engine registers every host
incidence watch. The protected backup contribution is part of the
same physical paid list as the ordinary fractional support. -/
theorem pay_local_watched_degrees (N : bulkPaidCutoff K c (d+1) G h α ρ ε μ M η≤v)
    (order : 2≤v) (power : 1≤d) (degreeMeter : ((K+1:Nat):Rat)≤M)
    (root : ∀ a,RootedBulk (F a)) (inc : ∀ a,(F a).freeIncident)
    (z : BulkSizes v G h D b r n ℓ)
    (chosen : A.Sample st σ δ e) (e0 : 0≤e) (α1 : 1≤α)
    (ε0 : 0<ε) (μ0 : 0<μ) (M1 : 1≤M) (η0 : 0<η)
    (slack : μ+rowError K α ρ δ e+ε≤1)
    (U V : BulkProgram F P) (colors : BulkPalette U V)
    (main : ∀ a,(U.menu a).item∈A.jobs ∧ (U.menu a).LocalAdmitted st σ)
    (aux : ∀ a,(V.menu a).item∈A.jobs ∧ (V.menu a).LocalAdmitted st σ)
    (cap : t*v.log2^3≤v) (guests : g≤2*v)
    (attached : ∀ a,(F a).attached) (boundary : BulkBoundaryCap F t)
    (degree : ∀ t : AtomChoice F,∀ x,Binary.count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=F) t.1 then 2 else 0))
    (slots : ∀ i y,((List.finRange j).map fun a =>
      (U.menu a).atSlot st σ i y).sum≤1)
    (physical : ∀ f,((List.finRange j).map fun a =>
      (U.menu a).atPhysical st σ f).sum≤1)
    (tests : List (BulkWatch F)) (meter : ∀ W∈tests,BulkMeter F M W) (many : tests.length≤v^d) :
    ∃ B : State (atomChoiceHypergraph (U.live st σ)),
    ∃ result : BulkReceipt (U.live st σ) (V.live st σ) B
      (PinColor.copiesAt v (bulkHostFraction K (bulkPointConstant K (α^K) ρ) μ M η)),
    (∀ W∈tests, Box (W.cost result.paid.choices -
      W.mean (U.live st σ) (U.normalized st σ)) (η*(v:Rat))) ∧
    ∀ y, Box ((Binary.count (result.paid.choices.flatMap AtomChoice.edges) (fun f => backupTouches f y):Rat)-
      ((((List.finRange j).map fun a => ((List.finRange (F a).fixed).map fun i =>
        contact (F a) i y).sum).sum:Rat)+(ordinaryDegreeWatch (fun a => beforeActivation (F a)) y).mean
          (U.preactivation.live st σ) (U.preactivation.normalized st σ))) (η*(v:Rat)) := by
  let suite := ordinaryDegreeMenu F tests
  have capacity : suite.length≤v^(d+1) := ordinary_degree_count order d power tests many
  have bounded : ∀ W∈suite,BulkMeter F M W := by
    intro W w
    rcases List.mem_append.mp w with w|w
    · exact meter W w
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp w
    exact ordinary_degree_meter (fun a => (bounds (main a).1).1.rank) M degreeMeter y
  obtain ⟨B,Q,watch⟩ := pay_local N z chosen e0 α1 ε0 μ0 M1 η0 slack U V colors main aux
    cap guests attached boundary degree slots physical suite bounded capacity
  refine ⟨B,Q,⟨fun W m => watch W (List.mem_append_left _ m),?_⟩⟩
  intro y
  have exactCount := ordinary_degree_value Q.paid y root inc
  have same := U.ordinary_degree_mean_provisional st σ (fun a => (main a).2) y
  have found := watch _ (ordinary_degree_mem tests y)
  rw [←exactCount,←same]
  have eq : ∀ a b c : Rat,a+b-(b+c)=a-c := by intros;grind
  rw [eq]
  exact found
end BHPT.AtomPrep.PinMerge.PublicBulk

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkProgram AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
variable (B : BulkBoard R v c) {limit : Fin g→Nat} {e η : Rat}

theorem provisional_degree_bill (early : B.Earlier) (cost : D.Costed w v limit)
    (within : ∀i,(F i).order≤v) (y : Fin v)
    (credit : ∀i,(B.degreeReport i y).Banked e) (thin : B.Sparse)
    (dom : D.Recrop U) {k : Nat} (mask : U.SmallCapture B.radius k B.label)
    (actual : Rat)
    (paid : Box (actual-((B.contacts y:Rat)+
      (ordinaryDegreeWatch B.job y).mean (B.program.live B.status B.tape)
        (B.program.normalized B.status B.tape))) (η*(v:Rat))) :
    B.degreeFloor e η k y≤actual := by
  have sup : (Stripe.column y).holds (B.incidence y) := by
    intro a x z nz
    apply (Stripe.at_column y _).mpr
    apply Classical.byContradiction
    intro bad
    exact nz (ite_eq_right bad)
  have h := B.score_mean (.column y) (B.incidence y) sup
  unfold watchMean at h
  rw [B.basic] at h
  change (ordinaryDegreeWatch B.job y).mean (B.program.live B.status B.tape)
        (B.program.normalized B.status B.tape)=B.scorePrice (B.incidence y) at h
  rw [h] at paid
  have pos := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have pay := Rat.mul_le_mul_of_nonneg_left paid.1 (Rat.le_of_lt pos)
  have billed := (B.incidence_calibration early cost within y credit).1
  have debt := B.debt_le thin cost dom mask e y
  apply Rat.le_of_mul_le_mul_right _ pos
  unfold degreeFloor
  have eq := Rat.div_mul_cancel (a:=B.incidentPlan y-B.degreeCost e k y) (Rat.ne_of_gt pos)
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard
