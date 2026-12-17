module
public import BHPT.PinDyadicFlat

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins
variable {l r m : Nat}

def labelKey (u : PlanAddress m) : Fin m :=
  match u.2 with | .inl x => x | .inr x => x

noncomputable def planReadSet (lines : Fin m→PinColor.Line l r) (n d : Nat) (x : Fin m) :
    List (PlanAddress m) := by
  classical
  exact (planAddresses m n).filter
    (fun u => decide (Within (possibleClash lines) (n*(d+1)) x (labelKey u)))

theorem plan_read_mem {lines : Fin m→PinColor.Line l r} {n d : Nat} {x : Fin m} {u : PlanAddress m} :
    u∈planReadSet lines n d x ↔ u∈planAddresses m n ∧
       Within (possibleClash lines) (n*(d+1)) x (labelKey u) := by
  classical simp [planReadSet]

noncomputable def underPlan {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (x : Fin m) (ω : PlanAddress m→Bool) : Rat :=
  indicator ((executePlan P (readPlan ω) d).mask x)

theorem plan_selection_reads {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (x : Fin m) :
    Reads (planReadSet lines n d x) (underPlan P d x) := by
  intro ω σ eq
  apply congrArg indicator
  apply execute_level_local
  intro a y alen near b
  let t : MergeAddress m := if b then .inr y else .inl y
  have h : labelKey (a,t)=y := by
    cases b <;> rfl
  have hx : (a,t)∈planReadSet lines n d x := plan_read_mem.mpr
    ⟨plan_address_mem n a t alen,by rw [h]; exact near⟩
  exact eq _ hx

theorem plan_selection_pair {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (x y : Fin m)
    (sep : ∀ a,Within (possibleClash lines) (n*(d+1)) x a→
      ¬Within (possibleClash lines) (n*(d+1)) y a) :
    expectation (planProb s) (planAddresses m n) (fun w => underPlan P d x w*underPlan P d y w)=
      pinPresence P s d x*pinPresence P s d y := by
  have sub : planReadSet lines n d x ⊆ planAddresses m n := fun _ h => (plan_read_mem.mp h).1
  have disj : ∀ a∈planReadSet lines n d y,a∉planReadSet lines n d x :=
    fun a hy hx => sep (labelKey a) (plan_read_mem.mp hx).2 (plan_read_mem.mp hy).2
  rw [disjoint_reads_product _ _ _ _ (plan_addresses_nodup _ _) sub disj _ _
    (plan_selection_reads P d x) (plan_selection_reads P d y)]
  unfold underPlan pinPresence
  rw [flat_plan_expectation P s d (fun A => indicator (A.mask x)),
    flat_plan_expectation P s d (fun A => indicator (A.mask y))]

theorem stable_result_as_matching {lines : Fin m→PinColor.Line l r} (A : StableMatching lines) :
    (((List.finRange m).filter A.mask).map lines).Pairwise
      (fun e f => ∀ v,PinColor.touch v e→¬PinColor.touch v f) := by
  apply List.pairwise_map.mpr
  have nd := (List.nodup_finRange m).filter A.mask
  apply nd.imp_of_mem
  intro x y hx hy ne p a b
  apply A.true_disjoint ⟨ne,(share_iff _ _).mpr ⟨p,a,b⟩⟩
  · exact (List.mem_filter.mp hx).2
  · exact (List.mem_filter.mp hy).2

end BHPT.AtomPrep.PinMerge
