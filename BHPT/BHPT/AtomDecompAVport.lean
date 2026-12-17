module
public import BHPT.AtomDecompNbills

@[expose] public section

/-! Pointwise two-ended debit for a delayed crop. Every charged
fixed port has a different opposite original neighbor, and every
opposite neighbor occurs in the actual link ledger. -/
namespace BHPT.AtomPrep.AnchorTopology
variable {K : Nat} {T : Tree} (D : AnchorTopology T K)

theorem partner_bound (x : Fin T.order) :
    (D.partners x).length≤D.linkDegree x := by
  rw [partners,List.length_append,linkDegree]
  apply Nat.add_le_add_left
  have one (L : List (Fin T.order)) :
      (if x∈L then 1 else 0)≤L.countP (fun a => decide (a=x)) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases e : a=x
      · subst a
        simp
      · simp [e,Ne.symm e,ih]
  generalize D.newOrder=L
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [List.flatMap_cons,List.countP_append]
    have h := one (D.earlier a)
    by_cases m : x∈D.earlier a
    · simp only [ite_eq_left m] at h
      simp [m]
      omega
    · simp [m]
      omega

end BHPT.AtomPrep.AnchorTopology

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Decomp
variable {g K w N : Nat} {F : Family g} {D : AtomDecomposition F K} {L : Fin g→Nat}
    (R : D.Expansion)

include R in
theorem linked_partner (i : Fin g) (p : Fin (F i).order) (a : Fin D.jobs.length)
    (m : p∈D.gates i a) (two : 2≤(D.job a).2.fixed.length) :
    ∃ q∈(D i).partners p,p≠q ∧ q∈D.gates i a := by
  obtain ⟨A,u,_⟩ := D.gates_at m
  have atI : D.here i a := congrArg Sigma.fst u
  obtain ⟨⟨x,y⟩,h,ne,hx,hy⟩ := R.debt i a ⟨atI,two⟩
  obtain ⟨r,k,l⟩ := List.mem_flatMap.mp h
  obtain ⟨s,b,e⟩ := List.mem_map.mp l
  cases e
  change x≠y at ne
  change x∈D.gates i a at hx
  change y∈D.gates i a at hy
  by_cases eq : p=x
  · subst p
    exact ⟨y,List.mem_append_left _ b,ne,hy⟩
  have t : p=y := by
    apply Classical.byContradiction
    intro no
    have nd : [p,x,y].Nodup := by simp [eq,no,ne]
    have sub : [p,x,y]⊆D.gates i a := by simp [List.cons_subset,m,hx,hy]
    have l := nd.length_le_of_subset sub
    have k := D.gates_two i a
    simp only [List.length_cons,List.length_nil] at l
    omega
  subst p
  exact ⟨x,List.mem_append_right _ (List.mem_filter.mpr
    ⟨k,decide_eq_true b⟩),Ne.symm ne,hx⟩

include R in
theorem two_debit (B : D.Costed w N L) (i) (p : Fin (F i).order) :
    (vertices fun a => p∈D.gates i a ∧ 2≤(D.job a).2.fixed.length).length≤
      (D i).linkDegree p := by
  refine Nat.le_trans ?_ ((D i).partner_bound p)
  apply inject_bound (nd _) _ (fun a q => p≠q ∧ q∈D.gates i a)
  · intro a h
    exact R.linked_partner i p a (mem_vertices.mp h).1 (mem_vertices.mp h).2
  · rintro a m b n q _ ⟨ne,qa⟩ ⟨_,qb⟩
    exact B.gate_pair ne (mem_vertices.mp m).1 qa (mem_vertices.mp n).1 qb

end BHPT.AtomPrep.AtomDecomposition.Expansion
