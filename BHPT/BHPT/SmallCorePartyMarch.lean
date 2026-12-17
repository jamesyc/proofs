module
public import BHPT.SmallCorePartyQuotas

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}


namespace Party
variable {E : List (Edge (m+1+p))}
  {P : List (Z.Party t)}

structure March (Z : Layout G F D n R δ β p qual)
    (E : List (Edge (m+1+p))) (P : List (Z.Party t)) where
  stage : Z.EarlyRun Z.hostGraph Z.internalDebits (E++spent P)
  contact : ∀ y∈Z.dedicatedLabels,(debitTargets (spent P) y).length≤3*t
  demand : ∀ y∈Z.dedicatedLabels,100*waiting P y≤51*n

def Inner (Z : Layout G F D n R δ β p qual) (E : List (Edge (m+1+p))) : Prop :=
  ∀ e∈E, e.low∈Z.outerLabels ∧ e.high∈Z.outerLabels

theorem donor_apart {x : Fin (m+1+p)} (h : x∈Z.dedicatedLabels) : x∉Z.outerLabels := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp Z.special_palettes_nodup).2.1).2.1
  exact fun u => (List.nodup_append.mp nd).2.2 x h x u rfl

theorem Inner.fresh (s : Inner Z E) {x : Fin (m+1+p)}
    (h : x∈primaryLabels F m p D ∨ x∈Z.dedicatedLabels) : debitTargets E x=[] := by
  have away : x∉Z.outerLabels := h.elim (fun a => Z.primary_outside_outer a) donor_apart
  unfold debitTargets
  rw [List.map_eq_nil_iff]
  apply List.filter_eq_nil_iff.mpr
  intro e em v
  rcases of_decide_eq_true v with rfl|rfl
  · exact away (s _ em).1
  exact away (s _ em).2

theorem March.before (A : March Z E P) (old : Inner Z E)
    (input : SortedInput F n m) (nd : (P.map Party.i).Nodup) {x : Fin (m+1+p)}
    (h : x∈primaryLabels F m p D ∨ x∈Z.dedicatedLabels) :
    (debitTargets (E++spent P) x).length≤4*t := by
  rw [debit_targets_add,old.fresh h,List.nil_append]
  rcases h with h|d
  · obtain ⟨a,am,rfl⟩ := List.mem_map.mp h
    exact pivot_bound P input nd am
  have := A.contact _ d
  omega

theorem March.next (A : March Z E P) (a : Z.Party t)
    (away : ∀ y∈a.b.poses,y∈Z.dedicatedLabels → y∉ban P)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits (E++spent P++a.b.old)) :
    Nonempty (March Z E (P++[a])) := by
  have added : spent (P++[a])=spent P++a.b.old := by simp [spent]
  have due (y : Fin (m+1+p)) : waiting (P++[a]) y=waiting P y+(a.b.atTail y).length := by
    simp only [waiting,bucket,duty,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.filter_append,List.length_append,id_eq,LeafGroup.atTail]
  refine ⟨⟨by rw [added,←List.append_assoc];exact run,?_,?_⟩⟩
  · intro y yd
    rw [added,debit_targets_add,List.length_append]
    by_cases yes : y∈a.b.poses
    · have lo : ¬2*t≤(debitTargets (spent P) y).length :=
        fun h => away _ yes yd (List.mem_append_left _ (List.mem_filter.mpr ⟨yd,decide_eq_true h⟩))
      have := a.cost y
      omega
    rw [a.untouched yes,List.length_nil,Nat.add_zero]
    exact A.contact _ yd
  intro y yd
  rw [due]
  by_cases yes : y∈a.b.poses
  · have lo : ¬n≤100*waiting P y :=
      fun h => away _ yes yd (List.mem_append_right _ (List.mem_filter.mpr ⟨yd,decide_eq_true h⟩))
    have := a.tips _ yd
    omega
  rw [a.b.atTail_none (fun h => yes (a.b.tails_live h)),List.length_nil,Nat.add_zero]
  exact A.demand _ yd

end Party
end BHPT.SmallCore.Regular.Layout
