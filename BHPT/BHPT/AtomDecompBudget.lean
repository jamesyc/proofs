module
public import BHPT.AtomDecompPlan

@[expose] public section

namespace BHPT.AtomPrep
namespace Decomp

theorem degree_le_cover {n : Nat} (G : Graph n) (x : Fin n) (N : List (Fin n))
    (cover : ∀ y,G.Adj x y→y∈N) : G.degree x≤N.length := by
  change (G.edges.filter (Graph.incident x)).length ≤ _
  apply inject_bound (G.nodup.filter _) N (fun e y => ∃ h,Edge.ofDistinct x y h=e)
  · intro e he
    obtain ⟨m,g⟩ := List.mem_filter.mp he
    rcases (show x=e.low ∨ x=e.high from of_decide_eq_true g) with k|k
    · subst x
      exact ⟨e.high,cover _ ⟨e,m,.inl ⟨rfl,rfl⟩⟩,_,Edge.canonical_low_high e⟩
    · subst x
      exact ⟨e.low,cover _ ⟨e,m,.inr ⟨rfl,rfl⟩⟩,_,Edge.canonical_high_low e⟩
  · rintro e _ f _ y _ ⟨_,hp⟩ ⟨_,hq⟩
    exact hp.symm.trans hq

theorem neighbors_le_degree {n : Nat} (G : Graph n) (x : Fin n) (N : List (Fin n))
    (d : N.Nodup) (mem : ∀ y∈N,G.Adj x y) : N.length≤G.degree x := by
  change _ ≤ (G.edges.filter (Graph.incident x)).length
  apply inject_bound d _ (fun y e => ∃ h,Edge.ofDistinct x y h=e)
  · intro y hy
    let h := Graph.adj_ne (mem y hy)
    refine ⟨_,List.mem_filter.mpr ⟨Graph.mem_edge_of_adj h (mem y hy),?_⟩,h,rfl⟩
    unfold Edge.ofDistinct; split <;> simp [Graph.incident,Edge.low,Edge.high]
  · rintro a _ b _ e _ ⟨p,hp⟩ ⟨q,hq⟩
    exact Classical.byContradiction (fun ne => Edge.distinct_from_one_endpoint p q ne (hp.trans hq.symm))

theorem sum_bounded {α : Type} (L : List α) (f : α→Nat) (k : Nat)
    (cap : ∀ x∈L,f x≤k) : (L.map f).sum ≤ k*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have p := cap _ (List.mem_cons_self ..)
    have q := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
    omega

end Decomp

namespace AnchorTopology
variable {T : Tree} {K : Nat} (D : AnchorTopology T K)

def meetings := D.newOrder.filter fun a => decide (2≤(D.earlier a).length)

def exceptions := (D.skeleton.filter fun x => decide (x∉D.hubs)) ++ D.meetings

def exceptionalCharge := (D.exceptions.map T.graph.degree).sum

def linkCount := (D.newOrder.map (fun a => (D.earlier a).length)).sum

theorem Sound.link_bound (h : D.Sound) : D.linkCount ≤ 2*D.newOrder.length :=
  Decomp.sum_bounded _ _ _ (fun a _ => h.earlierSmall a)

theorem Sound.pin_upper (h : D.Sound) (a) : (D.pins a).length ≤ T.size := by
  by_cases ha : a∈D.hubs
  · have nd : (D.pins a).Nodup :=
      (List.pairwise_flatMap.mp (List.nodup_append.mp (h.old_nodup D)).2.1).1 _ ha
    exact Nat.le_trans (Decomp.neighbors_le_degree T.graph a _ nd
      (fun x hx => ((h.pinsExact _ _).mp hx).2.2)) (List.length_filter_le _ _)
  · have p : D.pins a=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ m => ha ((h.pinsExact _ _).mp m).1)
    rw [p]; exact Nat.zero_le _

theorem Sound.pin_cover (h : D.Sound) {a} (ha : a∈D.hubs) :
    T.graph.degree a ≤ D.skeleton.length + (D.pins a).length := by
  rw [← List.length_append]
  apply Decomp.degree_le_cover
  intro x e
  by_cases s : x∈D.skeleton
  · exact List.mem_append_left _ s
  · exact List.mem_append_right _ ((h.pinsExact _ _).mpr ⟨ha,s,e⟩)

end AnchorTopology

namespace Decomp.Plan

variable {T : Tree} {K : Nat} (D : Plan T K)

theorem pin_lower {a} (ha : a∈D.topology.hubs)
    (l : 8*(D.topology.hubs.length+1)≤D.hubCut) :
    D.hubCut ≤ 2*(D.topology.pins a).length := by
  have h := D.sound.pin_cover _ ha
  have w := D.skeleton_bound
  have p := D.hub_iff.mp ha
  omega

theorem exceptional_bound :
    D.topology.exceptionalCharge ≤ D.hubCut * (8*(D.topology.hubs.length+1)) := by
  have len : D.topology.exceptions.length≤8*(D.topology.hubs.length+1) := by
    have a := D.skeleton_bound
    have b : D.topology.meetings.length ≤ D.topology.skeleton.length := D.meeting_count
    unfold AnchorTopology.exceptions
    rw [List.length_append]
    have c := List.length_filter_le (fun x => decide (x∉D.topology.hubs)) D.topology.skeleton
    omega
  refine Nat.le_trans (sum_bounded D.topology.exceptions T.graph.degree D.hubCut ?_)
    (Nat.mul_le_mul_left _ len)
  intro x m
  rcases List.mem_append.mp m with s|p
  · exact Nat.le_of_not_lt (fun h => of_decide_eq_true (List.mem_filter.mp s).2 (D.hub_iff.mpr h))
  · exact D.new_degree (List.mem_filter.mp p).1

theorem links_bound : D.topology.linkCount ≤ 2 * D.topology.newOrder.length :=
  D.sound.link_bound _

/-- Select the thresholds from literal powers of two; the root may be
chosen in advance. The topologies are not required to meet any realized
host labels. -/
theorem choose (T : Tree) (K : Nat) (r : Fin T.order) (b J l j : Nat)
    (hJ : 0<J) (hj : 0<j) :
    ∃ D : Plan T K, D.root=r ∧
      b≤D.hubCut ∧ D.hubCut≤b*2^J ∧
      l≤D.lowCut ∧ D.lowCut≤l*2^j ∧
      J*(D.hubCut*D.topology.hubs.length)≤4*T.size ∧
      j*(D.lowCut*(aboveDegree T D.lowCut).length)≤4*T.size := by
  obtain ⟨i,ii,ic⟩ := dyadic_degree_threshold T b J hJ
  obtain ⟨k,kk,kc⟩ := dyadic_degree_threshold T l j hj
  obtain ⟨P⟩ := prune_tree T K r
  have more (a t : Nat) : a≤a*2^t := by
    simpa only [Nat.pow_zero,Nat.mul_one] using
      Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0<2) (Nat.zero_le t))
  exact ⟨⟨r,b*2^i,l*2^k,P⟩,rfl,more _ _,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ii)),
    more _ _,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt kk)),ic,kc⟩

end Decomp.Plan
end BHPT.AtomPrep
