module
public import BHPT.SmallCorePeeledMarch
public import BHPT.SmallCoreExceptionalWorldCharges
public import BHPT.SmallCoreExceptionalDonorRates
public import BHPT.SmallCoreAssistedNativeEmptyRows

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {U : List (Fin (m+1+p))} {P : Z.PeelRates} {D₀ E : List (Edge (m+1+p))}

/-- Seed the actual later donor chronology from the literal earlier
peel. It need not assume fresh host pairs or an induced palette. -/
theorem peel_meter_seed
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (exactPeel : E.Perm D₀)
    (initialDegree : width n R≤P.degreeThreshold+(P.coreCap+1))
    (degreeBudget : Z.restLabels.length*width n R+
      Z.exceptionActive.length*(2*(P.coreCap+1))≤P.degreeThreshold*P.degreeAllowance)
    (leafBudget : Z.exceptionActive.length*P.leafCap≤P.leafThreshold*P.leafAllowance) :
    Nonempty (Z.PeelMeter P S.removed E []) := by
  let W := Z.restLabels
  have unique := List.nodup_append.mp Z.exception_separate
  have off {x} (xm : x∈Z.exceptionalLabels) : x∉W := fun h => unique.2.2 x xm x h rfl
  have panel (e) (em : e∈E) : onPanel Z.exceptionalLabels e :=
    let h := (S.debit_spec unique.1 e).mp (exactPeel.mem_iff.mp em)
    ⟨h.1,h.2.1⟩
  have degree : ∀ x∈W,(targetsInto (Z.internalDebits++E) W x).length≤P.degreeThreshold+(P.coreCap+1) := by
    intro x xm
    have zero := targets_into_empty E W x xm (fun e em q => off (panel _ em).1 q.1)
    have a := List.length_filter_le (fun y => decide (y∈W)) (debitTargets Z.internalDebits x)
    rw [target_into_append,zero,List.append_nil]
    exact Nat.le_trans a (Nat.le_trans (Z.internal_rest_bound x) initialDegree)
  have zeroCost : mass E (qCost W)=0 := by
    unfold mass
    rw [show E.map (qCost W)=E.map (fun _=>0) by
      apply List.map_congr_left
      intro e he
      have h := panel e he
      simp [qCost,off h.1,off h.2]]
    change mass E (fun _=>0)=0
    rw [mass_const,Nat.zero_mul]
  have all : S.removed.length≤Z.exceptionActive.length := by
    have h := S.future_count (List.nodup_append.mp unique.1).1
    omega
  have available (x) (hx : x∈S.removed) (y) (hy : y∈W) :
      (debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y := by
    have hx' : x∈Z.exceptionalLabels := List.mem_append_left _ (S.removed_original hx)
    have ne : x≠y := fun eq => off hx' (eq ▸ hy)
    let e := Edge.ofDistinct x y ne
    have ends : (e.low=x ∧ e.high=y) ∨ (e.high=x ∧ e.low=y) := by
      unfold e Edge.ofDistinct
      split <;> simp [Edge.low,Edge.high]
    refine ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete _,?_⟩,ends.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.1.symm,h.2.symm⟩)⟩
    intro hm
    rcases List.mem_append.mp hm with initial|earlier
    · have h : Orientation.name (x,y)∈Z.internalDebits.map Subtype.val := by
        rw [←Leaf.name_ofDistinct ne]
        exact List.mem_map_of_mem initial
      rw [←Orientation.name_swap (x,y),Prod.swap] at h
      exact Z.exceptional_no_internal hx' (Z.hit_internal_name h)
    · have h := panel _ earlier
      rcases ends with lo|hi
      · exact off (lo.2 ▸ h.2) hy
      exact off (hi.2 ▸ h.1) hy
  refine ⟨⟨run,available,degree,by simp [forestLoad,mass],?_,?_⟩⟩
  · rw [mass_append_exact,zeroCost,Nat.add_zero]
    exact Nat.le_trans
      (Nat.add_le_add Z.internal_rest_total (Nat.mul_le_mul_right _ all)) degreeBudget
  · simp only [mass,List.map_nil,List.sum_nil,Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ all) leafBudget

end BHPT.SmallCore.Regular.Layout
