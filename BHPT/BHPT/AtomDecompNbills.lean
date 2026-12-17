module
public import BHPT.AtomDecompNscope

@[expose] public section

/-! Exact per-guest exceptional role bills in chronological order.
The same original activation cannot pay for two jobs even after a
crop; the endpoint contact with the first hop is unique in a tree. -/
namespace BHPT.AtomPrep
open Decomp
variable {T : Tree} {v g K w N : Nat} {F : Family g}

namespace AnchorTopology
variable (D : AnchorTopology T K)

def debtPairs : List (Fin T.order × Fin T.order) :=
  D.newOrder.flatMap (fun a => (D.earlier a).map (Prod.mk a))

theorem debt_length : D.debtPairs.length=D.linkCount := by
  simp only [debtPairs,List.length_flatMap,List.length_map,linkCount]

end AnchorTopology

namespace AtomDecomposition
variable {D : AtomDecomposition F K} {L : Fin g→Nat}

namespace Expansion
variable (R : D.Expansion)

def Primary (a : Fin D.jobs.length) (p : Fin (F (D.job a).1).order) : Prop :=
  ∃ h, (D.job a).2.fixed.get ⟨(R.origin a).primary,h⟩=p

def ExceptionalPrimary (a : Fin D.jobs.length) : Prop :=
  ∃ p, R.Primary a p ∧ p∈(D (D.job a).1).exceptions

theorem exception_gate (i a) (h : D.here i a) (m : R.ExceptionalPrimary a) :
    ∃ p∈(D i).exceptions,p∈D.gates i a := by
  unfold here at h
  subst i
  obtain ⟨p,⟨b,rfl⟩,m⟩ := m
  exact ⟨_,m,(D.gates_eq (i:=(D.job a).1) (a:=a) (A:=(D.job a).2) rfl).symm ▸
    (D.job a).2.fixed.get_mem _⟩

def Two (D : AtomDecomposition F K) (i) (a) :=
  D.here i a ∧ 2≤(D.job a).2.fixed.length

include R in
theorem debt (i a) (m : Two D i a) :
    ∃ z∈(D i).debtPairs,z.1≠z.2 ∧ z.1∈D.gates i a ∧ z.2∈D.gates i a := by
  obtain ⟨h,t⟩ := m
  unfold here at h
  subst i
  let A := (D.job a).2
  let h₀ := (R.origin a).index (Nat.lt_of_lt_of_le (by decide : 0<2) t)
  let p : Fin A.fixed.length := ⟨_,h₀⟩
  have other : ∃ q : Fin A.fixed.length,q≠p := by
    by_cases b : p.val=0
    · exact ⟨⟨1,t⟩,fun eq => Nat.one_ne_zero ((congrArg Fin.val eq).trans b)⟩
    · exact ⟨⟨0,Nat.lt_of_lt_of_le (by decide : 0<2) t⟩,fun eq => b (congrArg Fin.val eq.symm)⟩
  obtain ⟨q,ne⟩ := other
  obtain ⟨x,y⟩ := R.primaryFirst a h₀ q ne
  have eq : D.gates (D.job a).1 a=A.fixed := D.gates_eq (A:=A) rfl
  rw [eq]
  exact ⟨(A.fixed.get q,A.fixed.get p),List.mem_flatMap.mpr ⟨_,x,
    List.mem_map.mpr ⟨_,List.mem_append_right _ y,rfl⟩⟩,
    fun e => ne (get_inj A.fixedDistinct e),A.fixed.get_mem _,A.fixed.get_mem _⟩

include R in
theorem bridge_count (B : D.Costed w N L) (i) :
    (vertices (Two D i)).length≤(D i).linkCount := by
  rw [←AnchorTopology.debt_length]
  apply inject_bound (nd _) _ (fun a z =>
    z.1≠z.2 ∧ z.1∈D.gates i a ∧ z.2∈D.gates i a)
  · exact fun a h => R.debt i a (mem_vertices.mp h)
  · exact fun _ _ _ _ _ _ m n => B.gate_pair m.1 m.2.1 m.2.2 n.2.1 n.2.2

variable (label : (i : Fin g)→Fin (F i).order→Fin v) (slot : Fin g→Fin v→Bool)
    (edge : Edge v→Bool)

theorem small_row (a) : (R.table label slot edge a).rowWeight ≤ 5*K :=
  (R.origin a).sorted.template_weight _ _ _ _

theorem border (B : D.Costed w N L) (i) (p : Fin (F i).order) :
    (((List.finRange D.jobs.length).map fun a =>
       if p∈D.gates i a then (R.table label slot edge a).rowWeight else 0)).sum ≤
       5*K*(F i).graph.degree p := by
  have t := Tariff.masked_bound (List.finRange D.jobs.length) (fun a => p∈D.gates i a)
    (fun a => (R.table label slot edge a).rowWeight) (5*K) (fun a _ => R.small_row _ _ _ a)
  rw [Tariff.vertices_eq] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (B.gate_count i p))

open Classical in
theorem primary_charge (B : D.Costed w N L) (i) :
    ((List.finRange D.jobs.length).map fun a => if D.here i a ∧ R.ExceptionalPrimary a
      then (R.table label slot edge a).rowWeight else 0).sum ≤ 5*K*(D i).exceptionalCharge := by
  apply Nat.le_trans (Tariff.charge_union _ _ (fun a => (R.table label slot edge a).rowWeight)
    (D i).exceptions (fun a p => p∈D.gates i a)
    (fun a _ h => R.exception_gate i a h.1 h.2))
  unfold AnchorTopology.exceptionalCharge
  rw [←Tariff.scalar]
  exact DegreeLedger.sum_map_le _ _ _ (fun p _ => R.border label slot edge B i p)

theorem site_bound (B : D.Costed w N L) (a) (x) :
    (R.table label slot edge a).siteWeight x≤1+L (D.job a).1 :=
  Nat.le_trans ((R.origin a).sorted.site_weight _ _ _ _ _)
    (Nat.add_le_add_left (B.interior _ _ (D.job_mem a) _
      ((R.origin a).same.mem_iff.mp ((R.origin a).sorted.free.get_mem x))) 1)

open Classical in
theorem secondary_charge (B : D.Costed w N L) (i) :
    ((List.finRange D.jobs.length).map fun a => if D.here i a
      then (R.rooted label slot edge a).specialWeight else 0).sum ≤
      (1+L i)*(D i).linkCount := by
  apply Nat.le_trans (m:=((List.finRange D.jobs.length).map fun a =>
    if Two D i a then 1+L i else 0).sum)
  · apply DegreeLedger.sum_map_le
    intro a _
    by_cases h : D.here i a
    · have p := (R.rooted label slot edge a).special_bound (R.fixed_le label slot edge a)
        (L (D.job a).1) (R.site_bound label slot edge B a)
      rw [ite_eq_left h]
      rw [show (D.job a).1=i from h] at p
      simp only [Two,h,true_and]
      exact p
    · simp [Two,h]
  · rw [Tariff.masked,Tariff.vertices_eq,DegreeLedger.sum_map_const]
    exact Nat.mul_le_mul_left _ (R.bridge_count B i)

/- Literal exceptional invoice on sorted paid coordinates. -/
open Classical in
noncomputable def exceptionCost (i : Fin g) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (R.table label slot edge a).free).map fun x =>
      if (R.table label slot edge a).guest=i ∧
         (R.ExceptionalPrimary a ∨ (R.rooted label slot edge a).Special x.val)
        then (R.table label slot edge a).siteWeight x else 0).sum).sum

theorem cost_upper (B : D.Costed w N L) (i) :
    R.exceptionCost label slot edge i≤5*K*(D i).exceptionalCharge+(1+L i)*(D i).linkCount := by
  classical
  apply Nat.le_trans _ (Nat.add_le_add (R.primary_charge label slot edge B i)
    (R.secondary_charge label slot edge B i))
  rw [←Graph.sum_map_add]
  apply DegreeLedger.sum_map_le
  intro a _
  have eq : ((R.table label slot edge a).guest=i) ↔ D.here i a := Iff.rfl
  by_cases h : D.here i a
  · by_cases m : R.ExceptionalPrimary a
    · simp only [eq,h,m,true_or,and_self,ite_true]
      exact Nat.le_add_right _ _
    · simp only [eq,h,m,false_or,true_and,and_false,ite_false,ite_true,Nat.zero_add]
      exact Nat.le_refl _
  · simp only [eq,h,false_and,ite_false,DegreeLedger.sum_map_const,Nat.zero_mul,
      Nat.zero_add,Nat.le_refl]

theorem budget (B : D.Costed w N L) (i) :
    w*R.exceptionCost label slot edge i≤N := by
  have h := Nat.mul_le_mul_left w (R.cost_upper label slot edge B i)
  have m := Nat.mul_le_mul_left w (Nat.mul_le_mul_right (D i).linkCount
    (show 1+L i≤2*L i from by have := B.one i; omega))
  have z := B.primary i
  have y := B.secondary i
  rw [Nat.mul_add,show w*(5*K*(D i).exceptionalCharge)=5*(w*(K*(D i).exceptionalCharge))
    by ac_rfl] at h
  rw [show w*(2*L i*(D i).linkCount)=2*(w*(L i*(D i).linkCount)) by ac_rfl] at m
  rw [Nat.mul_assoc] at z y
  omega

end Expansion
end AtomDecomposition
end BHPT.AtomPrep
