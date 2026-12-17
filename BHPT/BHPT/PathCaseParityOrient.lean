module
public import BHPT.PathCaseStageB
public import BHPT.PathCaseSideSample
public import BHPT.StockConcentration

@[expose] public section

/-! The first Stage-B orientation uses one fresh true bit per
physical edge of the already produced A residual. Shared-parent
incoming trials may repeat that bit; codegree terms use distinct
addresses within their own tuple. -/

namespace BHPT.PathCase.ParityOrientation
open Coins Nibble
variable {v : Nat}

def bit (p : RealLeafEdge v) : Edge v × Bool := (p.image,decide (p.parent.val<p.tip.val))

theorem follows (ω : Edge v → Bool) (p : RealLeafEdge v) :
    ω p.image=(bit p).2 ↔
      orientedTail ω p.image=p.parent ∧ orientedHead ω p.image=p.tip := by
  by_cases h : p.parent.val<p.tip.val
  · have a : p.image.low=p.parent := by simp [RealLeafEdge.image,Edge.ofDistinct,h,Edge.low]
    have b : p.image.high=p.tip := by simp [RealLeafEdge.image,Edge.ofDistinct,h,Edge.high]
    cases e : ω p.image <;> simp [bit,h,orientedTail,orientedHead,a,b,e,p.ne,p.ne.symm]
  · have a : p.image.low=p.tip := by simp [RealLeafEdge.image,Edge.ofDistinct,h,Edge.low]
    have b : p.image.high=p.parent := by simp [RealLeafEdge.image,Edge.ofDistinct,h,Edge.high]
    cases e : ω p.image <;> simp [bit,h,orientedTail,orientedHead,a,b,e,p.ne,p.ne.symm]

def term (N : Nat) (X : List (RealLeafEdge v)) : TestTerm (Edge v) :=
  ⟨X.map bit,(N:Rat)⁻¹,by
    cases N with
    | zero => change 0≤(0:Rat)⁻¹; rw [Rat.inv_zero]; exact Rat.le_refl
    | succ N => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))⟩

def observation (N : Nat) (X : List (List (RealLeafEdge v))) := X.map (term N)

theorem checks (ω : Edge v → Bool) (X : List (RealLeafEdge v)) :
    takes (X.map bit) ω=true ↔
      ∀ p∈X, orientedTail ω p.image=p.parent ∧ orientedHead ω p.image=p.tip := by
  rw [takes,List.all_map,List.all_eq_true]
  constructor <;> intro h x hx
  · have e := h x hx
    exact (follows ω x).mp (beq_iff_eq.mp e).symm
  · have e := (follows ω x).mpr (h x hx)
    exact beq_iff_eq.mpr e.symm

theorem termForecast (H : Graph v) (N : Nat) (X : List (RealLeafEdge v))
    (stock : X.map RealLeafEdge.image⊆H.edges) (distinct : (X.map RealLeafEdge.image).Nodup) :
    expectation (fun _ => (1/2:Rat)) H.edges (term N X).score =
      (N:Rat)⁻¹ * (1/2:Rat)^X.length := by
  change expectation _ _ (fun ω => (N:Rat)⁻¹*indicator (takes (X.map bit) ω)) = _
  rw [exp_scale,joint_event _ _ _ H.nodup]
  · congr 1
    rw [List.map_map]
    have k : (fun (p : RealLeafEdge v) =>
        prescribedWeight (1/2:Rat) (some (bit p).2)) = fun _ => 1/2 := by
      funext p
      cases (bit p).2 <;> simp [prescribedWeight] <;> grind
    change (X.map (fun p => prescribedWeight (1/2:Rat) (some (bit p).2))).prod =
      (1/2:Rat)^X.length
    rw [k]
    have prod (A : List (RealLeafEdge v)) : (A.map (fun _ => (1/2:Rat))).prod = (1/2:Rat)^A.length := by
      induction A with
      | nil => simp
      | cons a A ih => simp [ih,Rat.pow_succ,Rat.mul_comm]
    exact prod X
  · simpa only [List.map_map,Function.comp_def,bit] using distinct
  · simpa only [List.map_map,Function.comp_def,bit] using stock

theorem fullForecast (H : Graph v) (N : Nat) (X : List (List (RealLeafEdge v)))
    (stock : ∀ A∈X,A.map RealLeafEdge.image⊆H.edges)
    (distinct : ∀ A∈X, (A.map RealLeafEdge.image).Nodup) :
    expectation (fun _ => (1/2:Rat)) H.edges (score (observation N X)) =
      (X.map (fun A => (N:Rat)⁻¹*(1/2:Rat)^A.length)).sum := by
  have e : score (observation N X) = (fun ω => (X.map (fun A => (term N A).score ω)).sum) := by
    funext ω
    simp only [score,observation,List.map_map,Function.comp_def]
  rw [e,expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro A ha
  exact termForecast H N A (stock A ha) (distinct A ha)

/-- One orientation of the actual pre-parity physical graph. Terms
may share reads across candidate leaves, but the integrated cap
charges the measured number of repeated incident parents. -/
theorem choose (H : Graph v) {ι : Type} (T : List ι) (W : ι → List (List (RealLeafEdge v)))
    (K k b : Nat) (z : Rat) (z0 : 0<z)
    (large : sidesCutoff K k b z≤v) (size : T.length≤v^K)
    (terms : ∀ t∈T,(W t).length≤b*v)
    (stock : ∀ t∈T,∀ A∈W t,A.map RealLeafEdge.image⊆H.edges)
    (distinct : ∀ t∈T,∀ A∈W t,(A.map RealLeafEdge.image).Nodup)
    (rank : ∀ t∈T,∀ A∈W t,A.length≤k)
    (reads : ∀ t∈T,∀ a∈H.edges,
      (((observation v (W t))).filter (·.inspects a)).length ≤ (AtomPrep.PinMerge.sampleScale v)^2) :
    ∃ ω∈outcomes H.edges,∀ t∈T,
      -z < score (observation v (W t)) ω-
          ((W t).map (fun A => (v:Rat)⁻¹*(1/2:Rat)^A.length)).sum ∧
        score (observation v (W t)) ω-
          ((W t).map (fun A => (v:Rat)⁻¹*(1/2:Rat)^A.length)).sum < z := by
  have law : ∀ a∈H.edges,(0:Rat)≤1/2 ∧ (1/2:Rat)≤1 := by
    intro _ _
    have h := Rat.div_mul_cancel (a := 1) (show (2:Rat)≠0 by decide)
    constructor <;> apply Rat.le_of_mul_le_mul_right _ (show (0:Rat)<2 by decide)
    · rw [h,Rat.zero_mul]; decide
    · rw [h,Rat.one_mul]; decide
  obtain ⟨ω,hω,h⟩ := choose_repeated_at_cutoff K k b z z0 v large H.edges (fun _ => (1/2:Rat))
    T (fun t => observation v (W t)) H.nodup law size
    (fun t ht => by simpa only [observation,List.length_map] using terms t ht)
    (fun t ht q hq => by
      obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hq
      exact ⟨by simp [term,Rat.div_def],by simpa only [term,List.length_map] using rank t ht A ha⟩)
    reads
  refine ⟨ω,hω,fun t ht => ?_⟩
  have e := h t ht
  rwa [fullForecast H v (W t) (stock t ht) (distinct t ht)] at e

/-- Count of those literal records satisfied by the actual orientation. -/
def orientedRecords (ω : Edge v→Bool) (X : List (List (RealLeafEdge v))) : List (List (RealLeafEdge v)) :=
  X.filter (fun A => takes (A.map bit) ω)

theorem mem_orientedRecords (ω : Edge v→Bool) (X : List (List (RealLeafEdge v)))
    (A : List (RealLeafEdge v)) :
    A∈orientedRecords ω X ↔ A∈X ∧
      ∀ p∈A, orientedTail ω p.image=p.parent ∧ orientedHead ω p.image=p.tip := by
  rw [orientedRecords,List.mem_filter,checks]

theorem recordScore (N : Nat) (ω : Edge v→Bool) (X : List (List (RealLeafEdge v))) :
    score (observation N X) ω = ((orientedRecords ω X).length:Rat)*(N:Rat)⁻¹ := by
  unfold observation score
  rw [List.map_map]
  change (X.map (fun A => (N:Rat)⁻¹*indicator (takes (A.map bit) ω))).sum = _
  rw [rat_sum_map_scale]
  unfold indicator orientedRecords
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,Rat.mul_comm]

end BHPT.PathCase.ParityOrientation
