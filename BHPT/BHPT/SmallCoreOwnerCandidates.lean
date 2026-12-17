module
public import BHPT.SmallCoreOwnerLocalCutoff

@[expose] public section

/-! Extract independent original owner sites, rather than assume
the independence of a large roster of weighted candidates. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs

theorem adjacent_opposite_depth_parity (T : Tree) (root : Fin T.order)
    {x y : Fin T.order} (edge : T.graph.Adj x y) :
    T.graph.depth root x%2≠T.graph.depth root y%2 := by
  let px := Classical.choice (T.connected root x)
  let py := Classical.choice (T.connected root y)
  have link := Graph.adjacent_root_paths T.acyclic px py edge
  rw [Graph.depth_eq T.acyclic px,Graph.depth_eq T.acyclic py]
  rcases link with h | h
  · simp only [h,List.length_append,List.length_singleton]
    omega
  · simp only [h,List.length_append,List.length_singleton]
    omega

noncomputable def evenSites (T : Tree) (root : Fin T.order) (A : List (Fin T.order)) : List (Fin T.order) :=
  A.filter fun x => decide (T.graph.depth root x%2=0)

noncomputable def oddSites (T : Tree) (root : Fin T.order) (A : List (Fin T.order)) : List (Fin T.order) :=
  A.filter fun x => !decide (T.graph.depth root x%2=0)

theorem independent_half (T : Tree) (root : Fin T.order) (A : List (Fin T.order))
    (nd : A.Nodup) (many : 4000≤A.length) :
    ∃ Q : List (Fin T.order), Q.Sublist A ∧ Q.Nodup ∧ 2000≤Q.length ∧
      ∀ x y,x∈Q→y∈Q→¬T.graph.Adj x y := by
  classical
  let E := evenSites T root A
  let O := oddSites T root A
  have exactLen : E.length+O.length=A.length := Graph.length_filter_split A _
  by_cases enough : 2000≤E.length
  · refine ⟨E,List.filter_sublist,nd.filter _,enough,?_⟩
    intro x y xm ym edge
    have a : T.graph.depth root x%2=0 := of_decide_eq_true (List.mem_filter.mp xm).2
    have c : T.graph.depth root y%2=0 := of_decide_eq_true (List.mem_filter.mp ym).2
    exact adjacent_opposite_depth_parity T root edge (a.trans c.symm)
  · refine ⟨O,List.filter_sublist,nd.filter _,by omega,?_⟩
    intro x y xm ym edge
    have a := (List.mem_filter.mp xm).2
    have c := (List.mem_filter.mp ym).2
    have a' : T.graph.depth root x%2=1 := by
      have p := Nat.mod_lt (T.graph.depth root x) (by decide : 0<2)
      by_cases h : T.graph.depth root x%2=0
      · have f : (!decide (T.graph.depth root x%2=0))=true := a
        simp [h] at f
      · omega
    have c' : T.graph.depth root y%2=1 := by
      have p := Nat.mod_lt (T.graph.depth root y) (by decide : 0<2)
      by_cases h : T.graph.depth root y%2=0
      · have f : (!decide (T.graph.depth root y%2=0))=true := c
        simp [h] at f
      · omega
    exact adjacent_opposite_depth_parity T root edge (a'.trans c'.symm)

/-- The paper's owner weight condition gives enough candidate sites
while keeping the candidate set itself unchanged. -/
theorem owner_weight_inventory {A : List α} {w : α→Rat} (ρ t : Rat)
    (_ρ0 : 0≤ρ) (small : ρ≤(1:Rat)/400000) (t0 : 0<t)
    (maxSite : ∀ e∈A,w e≤2*ρ*t) (has : (1:Rat)/50*t≤rowMass A w) :
    4000≤A.length := by
  have mass := rowMass_le A w (fun _ => 2*ρ*t) maxSite
  rw [rowMass_const] at mass
  have bound := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt t0)
  have B : 0≤(A.length:Rat) := Rat.natCast_nonneg
  have s := Rat.mul_le_mul_of_nonneg_right bound B
  apply Rat.natCast_le_natCast.mp
  apply Rat.le_of_mul_le_mul_right _ t0
  grind

noncomputable def IndependentSupply.from_candidates {b : Nat} {F : Family (b/100)}
    (roots : ∀ i,Fin (F i).order) (A : ∀ i,List (Fin (F i).order))
    (distinct : ∀ i,(A i).Nodup) (enough : ∀ i,4000≤(A i).length) :
    IndependentSupply F := by
  let h i := independent_half (F i) (roots i) (A i) (distinct i) (enough i)
  exact ⟨(fun i => Classical.choose (h i)),
    (fun i => (Classical.choose_spec (h i)).2.1),
    (fun i x y xm ym => (Classical.choose_spec (h i)).2.2.2 x y xm ym),
    (fun i => (Classical.choose_spec (h i)).2.2.1)⟩

theorem candidates_preserved {b : Nat} {F : Family (b/100)}
    (roots : ∀ i,Fin (F i).order) (A : ∀ i,List (Fin (F i).order))
    (distinct : ∀ i,(A i).Nodup) (enough : ∀ i,4000≤(A i).length) (i : Fin (b/100)) :
    ((IndependentSupply.from_candidates roots A distinct enough).sites i).Sublist (A i) :=
  (Classical.choose_spec (independent_half (F i) (roots i) (A i) (distinct i) (enough i))).1

end BHPT.SmallCore.DiffuseOwner
