module
public import BHPT.SmallCoreOrdinaryReplay

@[expose] public section

/-! The actual ordinary replay is run on a policy-filtered graph, not
on the complete live host. Only safe regular-to-regular edges can
therefore enter its original-occurrence debit. -/
namespace BHPT.SmallCore
open SlotJoin

namespace OrdinaryPolicy
variable {w : Nat}

def admissible (fringe : List (Fin w)) (safe : Graph w) (x y : Fin w) : Prop :=
  x∈fringe ∨ y∈fringe ∨ safe.Adj x y

theorem admissible_swap {fringe : List (Fin w)} {safe : Graph w} {x y : Fin w}
    (h : admissible fringe safe x y) : admissible fringe safe y x :=
  h.elim (fun hx => .inr (.inl hx)) (fun h => h.elim (fun hy => .inl hy)
    (fun h => .inr (.inr (safe.adj_symm h))))

noncomputable def applyTo (host : Graph w) (fringe : List (Fin w)) (safe : Graph w) :
    Graph w := by
  classical
  exact ⟨host.edges.filter (fun e => decide (admissible fringe safe e.low e.high)),
    host.nodup.filter _⟩

theorem mem_policy {host : Graph w} {fringe : List (Fin w)} {safe : Graph w} {e : Edge w} :
    e∈(applyTo host fringe safe).edges ↔ e∈host.edges ∧ admissible fringe safe e.low e.high := by
  classical
  simp only [applyTo,List.mem_filter,decide_eq_true_eq]

theorem adj_policy {host : Graph w} {fringe : List (Fin w)} {safe : Graph w} {x y : Fin w} :
    (applyTo host fringe safe).Adj x y ↔ host.Adj x y ∧ admissible fringe safe x y := by
  constructor
  · rintro ⟨e,em,h | h⟩
    · exact ⟨⟨e,(mem_policy.mp em).1,.inl h⟩,h.1 ▸ h.2 ▸ (mem_policy.mp em).2⟩
    · exact ⟨⟨e,(mem_policy.mp em).1,.inr h⟩,h.1 ▸ h.2 ▸ admissible_swap (mem_policy.mp em).2⟩
  · rintro ⟨⟨e,em,h | h⟩,ok⟩
    · exact ⟨e,mem_policy.mpr ⟨em,h.1.symm ▸ h.2.symm ▸ ok⟩,.inl h⟩
    · exact ⟨e,mem_policy.mpr ⟨em,h.1.symm ▸ h.2.symm ▸ admissible_swap ok⟩,.inr h⟩

theorem preserves_cut {host : Graph w} {fringe : List (Fin w)} {safe : Graph w}
    {x y : Fin w} (hx : x∈fringe) (xy : host.Adj x y) : (applyTo host fringe safe).Adj x y :=
  adj_policy.mpr ⟨xy,.inl hx⟩

theorem preserves_safe {host : Graph w} {fringe : List (Fin w)} {safe : Graph w}
    {x y : Fin w} (xy : safe.Adj x y) (base : host.Adj x y) :
    (applyTo host fringe safe).Adj x y :=
  adj_policy.mpr ⟨base,.inr (.inr xy)⟩

theorem row_included {host : Graph w} {fringe : List (Fin w)} {safe : Graph w}
    {row : List (Edge w)} (old : row⊆host.edges) (zone : vertices row⊆fringe) :
    row⊆(applyTo host fringe safe).edges :=
  fun _ m => mem_policy.mpr ⟨old m,.inl (zone (mem_vertices.mpr ⟨_,m,.inl rfl⟩))⟩

theorem paid_safe {host : Graph w} {fringe zone : List (Fin w)} {safe : Graph w}
    {K p : Nat} (D : OrdinaryDebit (applyTo host fringe safe) zone K p)
    {x y : Fin w} (hx : x∉fringe) (hy : y∉fringe) (xy : D.spent.Adj x y) :
    safe.Adj x y := by
  obtain ⟨e,em,ends⟩ := xy
  have yes := (adj_policy.mp ⟨e,D.physical em,ends⟩).2
  exact (yes.resolve_left hx).resolve_left hy

theorem paid_available {host : Graph w} {fringe zone : List (Fin w)} {safe : Graph w}
    {K p : Nat} (D : OrdinaryDebit (applyTo host fringe safe) zone K p) :
    D.spent.edges⊆host.edges :=
  fun _ em => (mem_policy.mp (D.physical em)).1

theorem paid_append_nodup {host : Graph w} {old : List (Edge w)}
    {fringe zone : List (Fin w)} {safe : Graph w} {K p : Nat}
    (D : OrdinaryDebit (applyTo (debitForest host old) fringe safe) zone K p)
    (nd : old.Nodup) : (old++D.spent.edges).Nodup := by
  refine List.nodup_append.mpr ⟨nd,D.spent.nodup,?_⟩
  intro x xold y ynew eq
  exact (mem_debitForest.mp (paid_available D ynew)).2 (eq ▸ xold)

theorem paid_append_support {host : Graph w} {old : List (Edge w)}
    {fringe zone : List (Fin w)} {safe : Graph w} {K p : Nat}
    (D : OrdinaryDebit (applyTo (debitForest host old) fringe safe) zone K p)
    (sub : old⊆host.edges) : old++D.spent.edges⊆host.edges :=
  fun _ m => (List.mem_append.mp m).elim (fun h => sub h)
    (fun h => (mem_debitForest.mp (paid_available D h)).1)

theorem debit_rejoin {host : Graph w} {old next : List (Edge w)} {e : Edge w} :
    e∈(debitForest (debitForest host old) next).edges ↔
      e∈(debitForest host (old++next)).edges := by
  simp only [mem_debitForest,List.mem_append]
  grind

end OrdinaryPolicy
end BHPT.SmallCore
