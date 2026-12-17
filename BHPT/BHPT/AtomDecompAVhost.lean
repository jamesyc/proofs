module
public import BHPT.AtomDecompAVport

@[expose] public section

/-! Sum over the actual jobs and all their fixed indices,
without discarding the second occurrence when both labels are
being tested in one row. Holds before ordinary placement. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Decomp
variable {v g K w N : Nat} {F : Family g} {D : AtomDecomposition F K} {L : Fin g→Nat}
    (B : D.Costed w N L)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (z : Fin v)
    (use : Fin D.jobs.length→Prop) [DecidablePred use]

namespace Costed

include B in
theorem port_debit (a : Fin D.jobs.length) :
    ((List.finRange (D.job a).2.fixed.length).map (fun t =>
      if use a ∧ label (D.job a).1 ((D.job a).2.fixed.get t)=z then 1 else 0)).sum ≤
    ((List.finRange g).map fun i => ((D i).anchors.map fun p =>
      if label i p=z ∧ p∉(D i).hubs then
        if p∈D.gates i a ∧ use a then 1 else 0
      else 0).sum).sum := by
  refine Nat.le_trans ?_ (Tariff.point (List.mem_finRange (D.job a).1) (fun i =>
    ((D i).anchors.map fun p =>
      if label i p=z ∧ p∉(D i).hubs then
        if p∈D.gates i a ∧ use a then 1 else 0
      else 0).sum))
  let A := (D.job a).2
  apply Tariff.inject (List.nodup_finRange _) _ A.fixed.get
  · exact fun t _ => (B.active _ _ (D.job_mem a) _ (List.get_mem _ t)).1
  · exact fun _ _ _ _ e => get_inj A.fixedDistinct e
  · intro t _
    have m := List.get_mem A.fixed t
    have h := (B.active _ _ (D.job_mem a) _ m).2
    have eq : D.gates (D.job a).1 a=A.fixed := D.gates_eq (A:=A) rfl
    by_cases b : use a ∧ label (D.job a).1 ((D.job a).2.fixed.get t)=z
    · rw [ite_eq_left b,ite_eq_left (And.intro b.2 h),ite_eq_left
        (And.intro (eq.symm ▸ m) b.1)]
      exact Nat.le_refl _
    · rw [ite_eq_right b]
      exact Nat.zero_le _

include B in
theorem total_debit (price : (i : Fin g)→Fin (F i).order→Nat)
    (bound : ∀ i p,(vertices fun a => p∈D.gates i a ∧ use a).length≤price i p) :
    ((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (D.job a).2.fixed.length).map (fun t =>
        if use a ∧ label (D.job a).1 ((D.job a).2.fixed.get t)=z then 1 else 0)).sum).sum ≤
    ((List.finRange g).map fun i => ((D i).anchors.map fun p =>
      if label i p=z ∧ p∉(D i).hubs then price i p else 0).sum).sum := by
  let f := fun (i : Fin g) (p : Fin (F i).order) (a : Fin D.jobs.length) =>
    if label i p=z ∧ p∉(D i).hubs then
      if p∈D.gates i a ∧ use a then 1 else 0
    else 0
  apply Nat.le_trans (DegreeLedger.sum_map_le (List.finRange D.jobs.length) _
    (fun a => ((List.finRange g).map (fun i => ((D i).anchors.map fun p => f i p a).sum)).sum)
    (fun a _ => B.port_debit label z use a))
  rw [Tariff.swap _ _ (fun a i => ((D i).anchors.map fun p => f i p a).sum)]
  apply DegreeLedger.sum_map_le
  intro i _
  rw [Tariff.swap _ _ (fun a p => f i p a)]
  apply DegreeLedger.sum_map_le
  intro p _
  by_cases m : label i p=z ∧ p∉(D i).hubs
  · simp only [f,ite_eq_left m]
    have h := Tariff.masked_bound (List.finRange D.jobs.length)
      (fun a => p∈D.gates i a ∧ use a) (fun _ => 1) 1 (fun _ _ => Nat.le_refl _)
    rw [Tariff.vertices_eq,Nat.one_mul] at h
    exact Nat.le_trans h (bound _ _)
  · simp [f,m,DegreeLedger.sum_map_const]

include B in
theorem every_port :
    ((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (D.job a).2.fixed.length).map (fun t =>
        if label (D.job a).1 ((D.job a).2.fixed.get t)=z then 1 else 0)).sum).sum ≤
    ((List.finRange g).map fun i => ((D i).anchors.map fun p =>
      if label i p=z ∧ p∉(D i).hubs then (F i).graph.degree p else 0).sum).sum := by
  have h := B.total_debit label z (fun _ => True) (fun i => (F i).graph.degree)
    (fun i p => by simpa only [and_true] using B.gate_count i p)
  simpa only [true_and] using h

end Costed

theorem Expansion.dual_ports (R : D.Expansion) (B : D.Costed w N L)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (z : Fin v) :
    ((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (D.job a).2.fixed.length).map (fun t =>
        if 2≤(D.job a).2.fixed.length ∧ label (D.job a).1 ((D.job a).2.fixed.get t)=z
        then 1 else 0)).sum).sum ≤
    ((List.finRange g).map fun i => ((D i).anchors.map fun p =>
      if label i p=z ∧ p∉(D i).hubs then (D i).linkDegree p else 0).sum).sum :=
  B.total_debit label z (fun a => 2≤(D.job a).2.fixed.length)
    (fun i => (D i).linkDegree) (R.two_debit B)

end BHPT.AtomPrep.AtomDecomposition
