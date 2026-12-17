module
public import BHPT.PathCaseBudgetB

@[expose] public section

/-! Use the genuine Hall receipt to name the actual edge on each odd-host
role. Both half-roles of a passing guest are distinct physical edges. -/
namespace BHPT.PathCase.OddRow.OddReceipt
open BHPT.SmallCore

variable {v g : Nat} {J : OddRow g} {H : Graph v} {o : Fin v} {W : Fin g→Fin v→Bool}
  (P : J.OddReceipt H o W)

def edge (a : J.Role) : Edge v := P.selection.pick ⟨a,J.role_mem a⟩
def head (a : J.Role) : Fin v := other o (P.edge a)

theorem physical (a : J.Role) : P.edge a∈oddEdges H o :=
  (P.selection.legal ⟨a,J.role_mem a⟩).1

theorem head_free (a : J.Role) : W (J.roleGuest a) (P.head a)=true :=
  (P.selection.legal ⟨a,J.role_mem a⟩).2

theorem head_adj (a : J.Role) : H.Adj o (P.head a) := by
  obtain ⟨_,_,adj⟩ := odd_edge_for_other (P.physical a)
  exact adj

theorem head_away (a : J.Role) : o≠P.head a := Graph.adj_ne (P.head_adj a)

theorem head_used {a c : J.Role} (h : P.head a=P.head c) : a=c :=
  congrArg Subtype.val (P.selection.injective (other_inj (P.physical a) (P.physical c) h))

theorem advertised_edges : (J.roles.map P.edge).Perm (oddEdges H o) := by
  have h : J.roles.attach.map P.selection.pick=J.roles.map P.edge := by
    apply List.ext_getElem
    · simp
    · intro i a b
      simp [edge]
  exact (List.Perm.of_eq h.symm).trans P.exact

theorem every_odd_edge {e : Edge v} (h : e∈oddEdges H o) :
    ∃ a : J.Role,P.edge a=e := by
  obtain ⟨a,_,eq⟩ := List.mem_map.mp (P.advertised_edges.symm.subset h)
  exact ⟨a,eq⟩

private theorem edge_congr {a b c d : Fin v} (m : a≠b) (k : c≠d)
    (ea : a=c) (eb : b=d) : Edge.ofDistinct a b m=Edge.ofDistinct c d k := by
  subst c
  subst d
  rfl

theorem identified (a : J.Role) :
    Edge.ofDistinct o (P.head a) (P.head_away a)=P.edge a := by
  rcases other_incidence (P.physical a) with ⟨e,h⟩|⟨e,h⟩
  · have r : P.head a=(P.edge a).high := h
    exact (edge_congr (P.head_away a) (P.edge a).low_ne_high e r).trans
      (Edge.canonical_low_high (P.edge a))
  · have r : P.head a=(P.edge a).low := h
    exact (edge_congr (P.head_away a) (P.edge a).low_ne_high.symm e r).trans
      (Edge.canonical_high_low (P.edge a))

theorem pass_heads_distinct (i : Fin J.passing.length) :
    P.head (.passing (i,false))≠P.head (.passing (i,true)) :=
  fun h => Bool.noConfusion (congrArg Prod.snd (Role.passing.inj (P.head_used h)))

end BHPT.PathCase.OddRow.OddReceipt
