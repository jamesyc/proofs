module
public import BHPT.AtomDecompRegistry

@[expose] public section

namespace BHPT.AtomPrep
open PathCase
variable {T : Tree} {K : Nat} {P : BarePacking T} (C : CropPlan P)

/-- A designated site is an actual endpoint of one of the retained
requests. The condition refers to the original guest, not a host row. -/
def Designated (x : Fin T.order) : Prop :=
  ∃ a : Fin C.count, (C.request a).site 0=x ∨
    (C.request a).site (Fin.last (C.kind a).length)=x

theorem collar_not_marked (a : Fin C.count) (x : Fin 18)
    (outside : x.val+1=(C.kind a).offset ∨
      (C.kind a).offset+(C.kind a).length+1=x.val) :
    ¬ Designated C ((P.paths (C.source a)).label x) := by
  rintro ⟨b,d⟩
  have all (y : Fin ((C.kind b).length+1)) :
      (C.request b).site y ≠ (P.paths (C.source a)).label x := by
    intro e
    change (P.paths (C.source b)).label ((C.kind b).embed y)=_ at e
    by_cases z : a=b
    · subst b
      have v := congrArg Fin.val ((P.paths (C.source a)).distinct e)
      change (C.kind a).offset+y.val=x.val at v
      omega
    · exact P.vertexDisjoint (fun h => z (C.unique h.symm)) _ _ e
  exact d.elim (all _) (all _)

theorem has_unmarked_neighbor {x} (m : Designated C x) :
    ∃ y, T.graph.Adj x y ∧ ¬C.cutInterior y ∧ ¬Designated C y := by
  obtain ⟨a,d⟩ := m
  obtain ⟨b,c,_,_,_,_,l,r,e,f⟩ := crop_collar (P.paths (C.source a)) (C.kind a)
  rcases d with rfl|rfl
  · exact ⟨_,T.graph.adj_symm e,Decomp.Plan.keeps_collar C a b (.inl l),
      collar_not_marked C a b (.inl l)⟩
  · exact ⟨_,f,Decomp.Plan.keeps_collar C a c (.inr r),
      collar_not_marked C a c (.inr r)⟩

theorem unique_request {x} {a b : Fin C.count}
    (m : (C.request a).site 0=x ∨ (C.request a).site (Fin.last (C.kind a).length)=x)
    (n : (C.request b).site 0=x ∨ (C.request b).site (Fin.last (C.kind b).length)=x) : a=b := by
  apply Classical.byContradiction
  intro h
  rcases m with m|m <;> rcases n with n|n <;>
    exact C.request_disjoint h _ _ (m.trans n.symm)

namespace Decomp.Plan
variable (D : Plan T K) (high : 2≤D.hubCut) (ok : D.Clear C)

theorem eligible {A x} (m : A∈(D.cut C high ok).jobs)
    (hx : x∈A.free) (mark : Designated C x) : (D.cut C high ok).EndSite x A := by
  obtain ⟨a,d⟩ := mark
  obtain ⟨B,Q,b,q,_⟩ := D.separated_endpoints C high ok a
  rcases d with rfl|rfl
  · exact (D.cut C high ok).jobs_unique B b.1 A m _ b.2.1 hx ▸ b
  · exact (D.cut C high ok).jobs_unique Q q.1 A m _ q.2.1 hx ▸ q

theorem marked_leaf {A x} (m : A∈(D.cut C high ok).jobs)
    (hx : x∈A.free) (mark : Designated C x) :
    ∃ y∈A.free, ¬Designated C y ∧ T.graph.Adj x y ∧
      ∀ z, T.graph.Adj x z → ¬C.cutInterior z → z=y := by
  obtain ⟨u,h,e,one⟩ := (D.eligible C high ok m hx mark).2.2
  obtain ⟨y,a,k,w⟩ := has_unmarked_neighbor C mark
  have eq := one y a k
  exact ⟨u,h,eq ▸ w,e,one⟩

theorem ordinary_root {A} (m : A∈(D.cut C high ok).jobs) :
    ∃ x∈A.free,¬Designated C x := by
  obtain ⟨x,h⟩ := List.exists_mem_of_length_pos A.positive
  by_cases k : Designated C x
  · obtain ⟨y,w,u,_⟩ := D.marked_leaf C high ok m h k
    exact ⟨y,w,u⟩
  · exact ⟨x,h,k⟩

theorem ordinary_entrance {A p x} (m : A∈(D.cut C high ok).jobs) (u : p∈A.fixed)
    (w : x∈A.free) (e : T.graph.Adj p x) : ¬Designated C x := by
  intro mark
  obtain ⟨y,h,_,_,one⟩ := D.marked_leaf C high ok m w mark
  have live := fun t => (D.cut C high ok).safe p t ((D.cut C high ok).fixed m u)
  have eq := one p (T.graph.adj_symm e) live
  exact A.fresh _ h (eq ▸ u)

end Decomp.Plan
end BHPT.AtomPrep
