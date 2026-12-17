module
public import BHPT.AtomDecompOgroup

@[expose] public section

/-! Point loads before grouping and their debits at the actual
host labels. The constant 1 handles primary-edge counts; 5K
handles the full mass of the attached rows. After grouping, the
required bound is on the entire guest and not 5K per destination. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Decomp
variable {g K w N v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)

theorem due_formula (i u f) (p : Fin (F i).order) :
    R.due i u [] f p =
      ((D.atGuest i).map fun a => if p∈R.port i u a then f a else 0).sum := by
  unfold due Tariff.issue
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [R.roster_here,AnchorTopology.Sound.count_once _ (R.port_nodup _ _ _)]
  by_cases h : p∈R.port i u a <;> simp [h]

theorem due_count (i u) (p : Fin (F i).order) :
    R.due i u [] (fun _ => 1) p =
      ((D.atGuest i).filter fun a => decide (p∈R.port i u a)).length := by
  rw [R.due_formula,Tariff.masked,DegreeLedger.sum_map_const,Nat.one_mul]

theorem due_local (b : D.Costed w N L) (i u f) (p : Fin (F i).order)
    (k : Nat) (cap : ∀ a∈D.atGuest i, p∈R.port i u a→ f a≤k) :
    R.due i u [] f p≤k*(F i).graph.degree p := by
  rw [R.due_formula,Tariff.masked]
  let V := (D.atGuest i).filter fun a => decide (p∈R.port i u a)
  have sub : V⊆vertices fun a => p∈D.gates i a := by
    intro a m
    exact mem_vertices.mpr (R.port_subset i u a (of_decide_eq_true (List.mem_filter.mp m).2))
  have d : V.Nodup := (nd _).filter _
  exact Nat.le_trans (sum_bounded V f k (fun a m => cap _ (List.mem_filter.mp m).1
    (of_decide_eq_true (List.mem_filter.mp m).2)))
    (Nat.mul_le_mul_left _ (Nat.le_trans (d.length_le_of_subset sub) (b.gate_count i p)))

theorem primaries (b : D.Costed w N L) (i) (p : Fin (F i).order) :
    ((D.atGuest i).filter fun a => decide (p∈R.port i .primary a)).length≤
      (F i).graph.degree p := by
  rw [←R.due_count]
  simpa only [Nat.one_mul] using
    R.due_local b i .primary (fun _ => 1) p 1 (fun _ _ _ => Nat.le_refl _)

theorem due_zero (b : D.Costed w N L) (nh : D.NoHubPredecessor) (i u k f)
    (p : Fin (F i).order) (bad : p∉(D i).anchors ∨ p∈(D i).hubs) :
    R.due i u k f p=0 := by
  unfold due Tariff.issue
  rw [List.map_congr_left (g:=fun _ => 0) (fun a _ => by
    have off : (R.roster i u k a).countP (fun z => decide (z=p))=0 := by
      rw [List.countP_eq_length_filter]
      have empty : (R.roster i u k a).filter (fun z => decide (z=p))=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z m
        have eq := of_decide_eq_true (List.mem_filter.mp m).2
        subst z
        exact bad.elim (fun h => h (R.roster_subset b i u k a (List.mem_filter.mp m).1))
          (R.roster_nonhub b nh i u k a _ (List.mem_filter.mp m).1)
      rw [empty]
      rfl
    rw [off,Nat.mul_zero]),DegreeLedger.sum_map_const,Nat.zero_mul]

noncomputable def column (u : Face) (f : Fin D.jobs.length→Nat)
    (pick : (i : Fin g)→Fin (F i).order→Bool)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (x : Fin v) :=
  ((List.finRange g).map fun i =>
    (((D i).anchors.filter fun z => pick i z && decide (label i z=x)).map
      (R.due i u [] f)).sum).sum

theorem column_debit (b : D.Costed w N L) (u f pick)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (x : Fin v)
    (k : Nat) (cap : ∀ a, f a≤k) :
    R.column u f pick label x≤
      k*((List.finRange g).map fun i =>
        (((D i).anchors.filter fun z => pick i z && decide (label i z=x)).map
          (F i).graph.degree).sum).sum := by
  rw [←Tariff.scalar]
  apply DegreeLedger.sum_map_le
  intro i _
  rw [←Tariff.scalar]
  exact DegreeLedger.sum_map_le _ _ _ (fun z _ => R.due_local b _ _ _ z _ (fun a _ _ => cap a))

noncomputable def exceptionalColumn (f : Fin D.jobs.length→Nat)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (x : Fin v) :=
  R.column .primary f (fun i z => decide (z∈(D i).exceptions)) label x

theorem exceptional_column_debit (b : D.Costed w N L)
    (label : (i : Fin g)→Fin (F i).order→Fin v)
    (slot : Fin g→Fin v→Bool) (edge : Edge v→Bool) (x : Fin v) :
    R.exceptionalColumn (fun a => (R.table label slot edge a).rowWeight) label x≤
      5*K*((List.finRange g).map fun i =>
        (((D i).anchors.filter fun z => decide (z∈(D i).exceptions) &&
          decide (label i z=x)).map (F i).graph.degree).sum).sum :=
  R.column_debit b _ _ _ label x _ (R.small_row label slot edge)

end BHPT.AtomPrep.AtomDecomposition.Expansion
