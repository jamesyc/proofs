module
public import BHPT.AtomDecompKtotal

@[expose] public section

/-! Sum ledger at a physical host after actual placements. A
single guest contributes at most the degree of its unique anchor
there, never the degree of an arbitrary hub at that host. -/
namespace BHPT.AtomPrep.AtomDecomposition.Installed
open Decomp
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    (I : D.Installed v)

def weightedLinks (i : Fin g) (set : Fin v→Bool) : Nat :=
  (((D i).anchors.filter fun x => set (I.label i x)).map (D i).linkDegree).sum

theorem charged_set (i : Fin g) (set : Fin v→Bool) :
    I.weightedLinks i set =
    ((D i).newOrder.map (fun a => (((D i).earlier a).map
      fun p => (if set (I.label i a) then 1 else 0)+(if set (I.label i p) then 1 else 0)).sum)).sum :=
  (I.valid i).incident_charge (fun a => set (I.label i a))

theorem all_weight (i : Fin g) :
    I.weightedLinks i (fun _ => true)=2*(D i).linkCount := by
  rw [weightedLinks,List.filter_eq_self.mpr (fun _ _ => rfl)]
  exact (I.valid i).link_sum

theorem single_weight (i : Fin g) {p} (m : p∈(D i).anchors) :
    I.weightedLinks i (fun y => decide (y=I.label i p))=(D i).linkDegree p := by
  let L := (D i).anchors.filter (fun a => decide (I.label i a=I.label i p))
  have eq : L.Perm [p] := by
    apply (List.perm_ext_iff_of_nodup ((I.valid i).anchorsDistinct.filter _) (by simp)).mpr
    intro a
    rw [List.mem_singleton,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun e => I.inj i _ e.1 _ m e.2,fun e => e.symm ▸ (show p∈(D i).anchors ∧
      I.label i p=I.label i p from ⟨m,rfl⟩)⟩
  change (L.map (D i).linkDegree).sum=_
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    using (eq.map (D i).linkDegree).sum_nat

theorem weight_bound (i : Fin g) (x : Fin v) (k : Nat)
    (small : ∀ a∈(D i).anchors,a∉(D i).hubs → I.label i a=x → (F i).graph.degree a≤k) :
    I.weightedLinks i (fun y => decide (y=x))≤k := by
  by_cases hit : ∃ a∈(D i).anchors,I.label i a=x
  · obtain ⟨a,h,rfl⟩ := hit
    rw [I.single_weight i h]
    by_cases u : a∈(D i).hubs
    · rw [(I.valid i).link_zero (.inr u)]
      exact Nat.zero_le _
    · exact Nat.le_trans ((I.valid i).link_degree_le a) (small _ h u rfl)
  · have e : ((D i).anchors.filter fun a => decide (I.label i a=x))=[] :=
      List.eq_nil_iff_forall_not_mem.mpr fun a m => hit
        ⟨a,(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
    rw [weightedLinks,e]
    exact Nat.zero_le _

theorem total_weight :
    ((List.finRange g).map (fun i => I.weightedLinks i (fun _ => true))).sum =
      2*((List.finRange g).map (fun i => (D i).linkCount)).sum := by
  simp only [I.all_weight]
  generalize List.finRange g=L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.mul_add]

end BHPT.AtomPrep.AtomDecomposition.Installed
