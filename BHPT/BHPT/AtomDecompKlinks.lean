module
public import BHPT.AtomDecompBoundary

@[expose] public section

/-! Actual earlier/later link load at one immutable original vertex.
A bridge uses a first hop in a genuine ordinary component. -/
namespace BHPT.AtomPrep.AnchorTopology
open Decomp

variable {T : Tree} {K : Nat} (D : AnchorTopology T K)

/-- Both orientations contribute. A later neighbor occurs in the
second summand once for each *activation*, not each physical pair. -/
def linkDegree (a : Fin T.order) :=
  (D.earlier a).length+
    (D.newOrder.flatMap D.earlier).countP (fun q => decide (q=a))

def partners (a : Fin T.order) :=
  D.earlier a ++ (D.newOrder.filter fun b => decide (a∈D.earlier b))

namespace Sound
variable {D} (s : D.Sound)
include s

theorem later {a p} (m : p∈D.earlier a) : a∈D.newOrder :=
  (List.mem_append.mp m).elim
    (fun d => ((s.directExact a p).mp d).1) (fun b => ((s.bridgeExact a p).mp b).1)

theorem previous {a p} (m : p∈D.earlier a) : p∈D.anchors := by
  rcases s.earlier_prior D m with h|⟨h,_⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem new_not_old {a} (h : a∈D.newOrder) : a∉D.old :=
  fun b => (List.nodup_append.mp s.anchorsDistinct).2.2 a b a h rfl

theorem not_hub {a} (h : a∈D.newOrder) : a∉D.hubs :=
  fun b => s.new_not_old h (List.mem_append_left _ (s.hubsInside b))

theorem previous_nonhub {a p} (m : p∈D.earlier a) : p∉D.hubs := by
  rcases List.mem_append.mp m with direct|bridge
  · intro pin
    have ne := s.new_not_old (s.later m)
    have sk : a∉D.skeleton := fun h => ne (List.mem_append_left _ h)
    have pa := ((s.directExact a p).mp direct).2.2
    have q := (s.pinsExact p a).mpr ⟨pin,sk,pa⟩
    exact ne (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,pin,q⟩))
  · obtain ⟨_,A,b,pa,_⟩ := ((s.bridgeExact a p).mp bridge).2.2
    exact fixed_no_hub s b pa

theorem no_reverse {a p} (h : p∈D.earlier a) (q : a∈D.earlier p) : False := by
  have m := s.earlier_prior D h
  have n := s.earlier_prior D q
  have u := m.resolve_left (s.new_not_old (s.later q))
  have t := n.resolve_left (s.new_not_old (s.later h))
  exact (Nat.not_lt_of_ge (Nat.le_of_lt u.2)) t.2

theorem partner_exact {a b} :
    b∈D.partners a ↔ b∈D.earlier a ∨ a∈D.earlier b := by
  simp only [partners,List.mem_append,List.mem_filter,decide_eq_true_eq]
  exact or_congr Iff.rfl ⟨And.right,fun h => ⟨s.later h,h⟩⟩

theorem partners_nd (a) : (D.partners a).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨s.earlierDistinct a,(s.newOrder_nodup D).filter _,?_⟩
  rintro x d _ b rfl
  exact s.no_reverse d (of_decide_eq_true (List.mem_filter.mp b).2)

theorem partner_active {a b} (m : b∈D.partners a) : b∈D.anchors ∧ b∉D.hubs ∧ b≠a := by
  rcases s.partner_exact.mp m with h|h
  · exact ⟨s.previous h,s.previous_nonhub h,earlier_irreflexive s h⟩
  · exact ⟨List.mem_append_right _ (s.later h),s.not_hub (s.later h),
      (earlier_irreflexive s h).symm⟩

theorem partner_side {a b} (m : b∈D.partners a) :
    T.graph.Adj a b ∨ D.Spanned a b := by
  rcases s.partner_exact.mp m with h|h <;> rcases List.mem_append.mp h with d|q
  · exact .inl (T.graph.adj_symm ((s.directExact _ _).mp d).2.2)
  · obtain ⟨ne,A,m,u,v⟩ := ((s.bridgeExact _ _).mp q).2.2
    exact .inr ⟨ne.symm,A,m,v,u⟩
  · exact .inl ((s.directExact _ _).mp d).2.2
  · exact .inr ((s.bridgeExact _ _).mp q).2.2

omit s in
theorem count_once {n : Nat} (L : List (Fin n)) (d : L.Nodup) (x : Fin n) :
    L.countP (fun y => decide (y=x)) = if x∈L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have q := List.nodup_cons.mp d
    by_cases h : x=a
    · subst a
      simp [ih q.2,q.1]
    · simp [ih q.2,h,Ne.symm h]

theorem links_exact (a) : D.linkDegree a=(D.partners a).length := by
  have f (L : List (Fin T.order)) :
      (L.flatMap D.earlier).countP (fun q => decide (q=a)) =
      (L.filter (fun b => decide (a∈D.earlier b))).length := by
    induction L with
    | nil => simp
    | cons b L ih =>
      rw [List.flatMap_cons,List.countP_append,ih,count_once _ (s.earlierDistinct _) _]
      by_cases h : a∈D.earlier b
      · simp [h,Nat.add_comm]
      · simp [h]
  rw [linkDegree,partners,List.length_append,f]

theorem link_zero {a} (h : a∉D.anchors ∨ a∈D.hubs) : D.linkDegree a=0 := by
  rw [s.links_exact,List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b m
  have e : a∈D.partners b := s.partner_exact.mpr (Or.symm (s.partner_exact.mp m))
  exact h.elim (fun q => q (s.partner_active e).1) (s.partner_active e).2.1

theorem hop_exists {a b} (m : b∈D.partners a) :
    ∃ z,T.graph.Adj a z ∧
      (z=b ∨ ∃ A∈D.atoms,a∈A.fixed ∧ b∈A.fixed ∧ z∈A.free) := by
  rcases s.partner_side m with d|⟨_,A,m,h,v⟩
  · exact ⟨b,d,.inl rfl⟩
  · obtain ⟨z,w,e⟩ := A.contact a h
    exact ⟨z,e,.inr ⟨A,m,h,v,w⟩⟩

theorem hop_unique {a b d z} (h : b∈D.partners a) (k : d∈D.partners a)
    (f : z=b ∨ ∃ A∈D.atoms,a∈A.fixed ∧ b∈A.fixed ∧ z∈A.free)
    (g : z=d ∨ ∃ A∈D.atoms,a∈A.fixed ∧ d∈A.fixed ∧ z∈A.free) : b=d := by
  rcases f with f|⟨A,u,m,l,t⟩ <;> rcases g with g|⟨B,r,p,q,v⟩
  · exact f.symm.trans g
  · exact False.elim (((s.freeCover z).mp ⟨B,r,v⟩).1 (f.symm ▸ (s.partner_active h).1))
  · exact False.elim (((s.freeCover z).mp ⟨A,u,t⟩).1 (g.symm ▸ (s.partner_active k).1))
  · have eq := s.freeUnique A u B r z t v
    subst B
    by_cases e : b=d
    · exact e
    have mb := (s.partner_active h).2.2
    have md := (s.partner_active k).2.2
    have nd : [a,b,d].Nodup := by simp [Ne.symm mb,Ne.symm md,e]
    have sub : [a,b,d]⊆A.fixed := by simp [List.cons_subset,m,l,q]
    have p := nd.length_le_of_subset sub
    have t := A.boundary
    simp only [List.length_cons,List.length_nil] at p
    omega

theorem link_degree_le (a : Fin T.order) : D.linkDegree a≤T.graph.degree a := by
  let L := vertices (T.graph.Adj a)
  have u := neighbors_le_degree T.graph a L (nd _) (fun _ h => mem_vertices.mp h)
  rw [s.links_exact]
  refine Nat.le_trans (inject_bound (s.partners_nd a) L
    (fun b z => z=b ∨ ∃ A∈D.atoms,a∈A.fixed ∧ b∈A.fixed ∧ z∈A.free) ?_ ?_) u
  · intro b m
    obtain ⟨z,e,h⟩ := s.hop_exists m
    exact ⟨z,mem_vertices.mpr e,h⟩
  · exact fun _ m _ r _ _ => s.hop_unique m r

end Sound
end BHPT.AtomPrep.AnchorTopology
