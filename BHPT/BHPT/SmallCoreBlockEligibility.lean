module
public import BHPT.SmallCoreSampleStockTransport
public import BHPT.SmallCoreForestPalette

@[expose] public section

/-! Native VL §2.1 palette: list the actual exclusions from the
current original-core embeddings, ownership roster and used simple
edges. A candidate gets a physical extension and a fresh edge packet. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs

structure State (F : Family b) where
  live : (i : Fin b)→List (Fin (F i).order)
  distinct : ∀ i,(live i).Nodup
  placement : (i : Fin b)→PartialEmbedding (F i).graph (Edge.graphComplete b) (live i)
  used : Graph b

inductive Mode (b : Nat)
  | directed
  | owners (ownersOf : Fin b→List (Fin b))

def ownedBy (O : Fin b→List (Fin b)) (i : Fin b) : List (Fin b) :=
  (List.finRange b).filter fun v => decide (i∈O v)

theorem owned_by_iff (O : Fin b→List (Fin b)) (i v : Fin b) :
    v∈ownedBy O i↔i∈O v := by simp [ownedBy,List.mem_finRange]

namespace State
variable {F : Family b} (S : State F)

def occupied (i : Fin b) : List (Fin b) := (S.live i).map (S.placement i).image

private theorem mapped_live_nodup (L : List α) (nd : L.Nodup) (f : α→β)
    (inj : ∀ x∈L,∀ y∈L,f x=f y→x=y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have h := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih h.2 (fun x xm y ym eq =>
      inj x (List.mem_cons_of_mem _ xm) y (List.mem_cons_of_mem _ ym) eq)⟩
    intro used
    obtain ⟨x,xm,eq⟩ := List.mem_map.mp used
    exact h.1 ((inj x (List.mem_cons_of_mem _ xm) a List.mem_cons_self eq) ▸ xm)

theorem occupied_nodup (i : Fin b) : (S.occupied i).Nodup :=
  mapped_live_nodup _ (S.distinct i) _ (fun _ xm _ ym eq => (S.placement i).injectiveOn xm ym eq)

def usersOf (a : Fin b) : List (Fin b) :=
  (List.finRange b).filter fun i => decide (a∈S.occupied i)

theorem users_iff (a i : Fin b) : i∈S.usersOf a↔a∈S.occupied i := by
  simp [usersOf,List.mem_finRange]

noncomputable def predecessorNames (i : Fin b) (u : Fin (F i).order) : List (Fin b) := by
  classical
  exact ((S.live i).filter fun v => decide ((F i).graph.Adj u v)).map (S.placement i).image

theorem predecessor_names_iff (i : Fin b) (u : Fin (F i).order) (x : Fin b) :
    x∈S.predecessorNames i u↔∃ v∈S.live i,(F i).graph.Adj u v ∧ (S.placement i).image v=x := by
  classical
  unfold predecessorNames
  constructor
  · intro h
    obtain ⟨v,vm,eq⟩ := List.mem_map.mp h
    obtain ⟨vl,ad⟩ := List.mem_filter.mp vm
    exact ⟨v,vl,of_decide_eq_true ad,eq⟩
  · intro h
    obtain ⟨v,vl,ad,eq⟩ := h
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨vl,decide_eq_true ad⟩,eq⟩

noncomputable def usedNeighbors (a : Fin b) : List (Fin b) :=
  forestNeighbors S.used (List.finRange b) a

theorem used_neighbors_iff (a x : Fin b) : x∈S.usedNeighbors a↔S.used.Adj a x := by
  exact ⟨fun h => (mem_forestNeighbors.mp h).2,
    fun h => mem_forestNeighbors.mpr ⟨List.mem_finRange _,h⟩⟩

def protectionBans (i : Fin b) : Mode b→List (Fin b)
  | .directed => S.usersOf i
  | .owners O => (ownedBy O i).flatMap fun v =>
      ((O v).filter fun j => decide (j≠i)).flatMap S.occupied

noncomputable def edgeBans (i : Fin b) (u : Fin (F i).order) : List (Fin b) :=
  (S.predecessorNames i u).flatMap S.usedNeighbors

noncomputable def coreBans (i : Fin b) (u : Fin (F i).order) (mode : Mode b) : List (Fin b) :=
  S.occupied i ++ (S.protectionBans i mode ++ S.edgeBans i u)

noncomputable def offered (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) : List (Fin b) :=
  maskForest base (S.coreBans i u mode ++ extra)

theorem offered_nodup (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (nd : base.Nodup) :
    (S.offered i u mode base extra).Nodup := maskForest_nodup nd

theorem allowed_iff (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (a : Fin b) :
    a∈S.offered i u mode base extra↔
      a∈base ∧ a∉S.occupied i ∧ a∉S.protectionBans i mode ∧ a∉extra ∧
      ∀ y∈S.predecessorNames i u,¬S.used.Adj y a := by
  constructor
  · intro h
    have w := mem_maskForest.mp h
    refine ⟨w.1,?_,?_,?_,?_⟩
    · exact fun e => w.2 (List.mem_append_left _ (List.mem_append_left _ e))
    · exact fun e => w.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ e)))
    · exact fun e => w.2 (List.mem_append_right _ e)
    · intro y hy ed
      have pay : a∈S.edgeBans i u :=
        List.mem_flatMap.mpr ⟨y,hy,(S.used_neighbors_iff y a).mpr ed⟩
      exact w.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ pay)))
  · intro h
    exact mem_maskForest.mpr ⟨h.1,fun all => by
      rcases List.mem_append.mp all with core | extra
      · rcases List.mem_append.mp core with occ | pending
        · exact h.2.1 occ
        · rcases List.mem_append.mp pending with shield | due
          · exact h.2.2.1 shield
          · obtain ⟨y,hy,pay⟩ := List.mem_flatMap.mp due
            exact h.2.2.2.2 y hy ((S.used_neighbors_iff y a).mp pay)
      · exact h.2.2.2.1 extra⟩

end State

theorem flatMap_cap (L : List α) (f : α→List β) (D : Nat)
    (bound : ∀ a∈L,(f a).length≤D) : (L.flatMap f).length≤D*L.length := by
  rw [List.length_flatMap,←DegreeLedger.sum_map_const L D]
  exact DegreeLedger.sum_map_le _ _ _ bound

namespace State
variable {F : Family b} (S : State F)

theorem owners_ban_length (i : Fin b) (O : Fin b→List (Fin b)) (T W Omax : Nat)
    (guests : ∀ j,(S.occupied j).length≤T)
    (responsible : (ownedBy O i).length≤W) (ownerCount : ∀ x,(O x).length≤Omax) :
    (S.protectionBans i (.owners O)).length≤T*Omax*W := by
  change ((ownedBy O i).flatMap (fun v =>
    ((O v).filter (fun j => decide (j≠i))).flatMap S.occupied)).length≤_
  apply Nat.le_trans (flatMap_cap _ _ (T*Omax) (fun v _ => ?_))
    (Nat.mul_le_mul_left _ responsible)
  apply Nat.le_trans (flatMap_cap _ S.occupied T (fun j _ => guests j))
  exact Nat.mul_le_mul_left _ (Nat.le_trans (List.length_filter_le _ _) (ownerCount v))

theorem side_budget (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (nd : base.Nodup) (T Q P C D : Nat)
    (guestCount : (S.occupied i).length≤T)
    (protectCount : (S.protectionBans i mode).length≤P)
    (previous : (S.predecessorNames i u).length≤C)
    (incidence : ∀ y∈S.predecessorNames i u,(S.usedNeighbors y).length≤D)
    (more : extra.length≤Q) :
    base.length≤(S.offered i u mode base extra).length+T+P+D*C+Q := by
  have bound := maskForest_length (banned:=S.coreBans i u mode++extra) nd
  change base.length≤(S.offered i u mode base extra).length+(S.coreBans i u mode++extra).length at bound
  have debt := Nat.le_trans (flatMap_cap _ _ D incidence) (Nat.mul_le_mul_left D previous)
  change (S.edgeBans i u).length≤D*C at debt
  simp only [coreBans,List.length_append] at bound
  omega

noncomputable def newEdges (a : Fin b) (P : List (Fin b)) : List (Edge b) := by
  classical
  exact (Edge.complete b).filter fun e => decide ((e.low=a ∧ e.high∈P) ∨ (e.high=a ∧ e.low∈P))

theorem new_edges_nodup (a : Fin b) (P : List (Fin b)) : (newEdges a P).Nodup := by
  classical
  exact (Edge.complete_nodup b).filter _

theorem new_edge_spec {a : Fin b} {P : List (Fin b)} {e : Edge b} :
    e∈newEdges a P↔(e.low=a ∧ e.high∈P) ∨ (e.high=a ∧ e.low∈P) := by
  classical
  simp [newEdges,Edge.mem_complete]

theorem new_supply (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (a : Fin b) (pick : a∈S.offered i u mode base extra) :
    ∀ e∈newEdges a (S.predecessorNames i u),e∉S.used.edges := by
  have law := (S.allowed_iff i u mode base extra a).mp pick
  intro e fresh old
  rcases new_edge_spec.mp fresh with ⟨left,right⟩ | ⟨left,right⟩
  · exact law.2.2.2.2 _ right ⟨e,old,.inr ⟨rfl,left.symm⟩⟩
  · exact law.2.2.2.2 _ right ⟨e,old,.inl ⟨rfl,left.symm⟩⟩

def addUsed (N : List (Edge b)) (nd : N.Nodup) (disjoint : ∀ e∈N,e∉S.used.edges) : Graph b :=
  ⟨S.used.edges++N,List.nodup_append.mpr ⟨S.used.nodup,nd,
    fun _ hx y hy q => disjoint y hy (q ▸ hx)⟩⟩

theorem new_edge_pays (a y : Fin b) (ne : a≠y) (P : List (Fin b)) (yes : y∈P) :
    Edge.ofDistinct a y ne∈newEdges a P := by
  apply new_edge_spec.mpr
  unfold Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high,yes]

/-- Inserting this original vertex pays every incident prior core edge
on its actual endpoints, without reusing any edge already paid. -/
theorem physical_extension (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (a : Fin b) (fresh : u∉S.live i)
    (pick : a∈S.offered i u mode base extra) :
    ∃ f : PartialEmbedding (F i).graph (Edge.graphComplete b) (u::S.live i),
      f.image u=a ∧ (∀ z∈S.live i,f.image z=(S.placement i).image z) ∧
      ∀ z∈S.live i,(F i).graph.Adj u z→
        ∃ e∈newEdges a (S.predecessorNames i u),e∉S.used.edges ∧
          ((e.low=a ∧ e.high=f.image z) ∨ (e.high=a ∧ e.low=f.image z)) := by
  have legal := (S.allowed_iff i u mode base extra a).mp pick
  have ne (z : Fin (F i).order) (zlive : z∈S.live i) : a≠(S.placement i).image z := fun eq =>
    legal.2.1 (List.mem_map.mpr ⟨z,zlive,eq.symm⟩)
  have eOK : ∀ z∈S.live i,(F i).graph.Adj u z→
      (Edge.graphComplete b).Adj a ((S.placement i).image z) :=
    fun z h _ => Graph.adj_complete.mpr (ne z h)
  let f := (S.placement i).grow u a fresh legal.2.1 eOK
  have old (z : Fin (F i).order) (zlive : z∈S.live i) :
      f.image z=(S.placement i).image z := (S.placement i).grow_old fresh legal.2.1 eOK zlive
  refine ⟨f,(S.placement i).grow_self fresh legal.2.1 eOK,old,?_⟩
  intro z zlive ed
  let e := Edge.ofDistinct a ((S.placement i).image z) (ne z zlive)
  have yes := (S.predecessor_names_iff i u ((S.placement i).image z)).mpr ⟨z,zlive,ed,rfl⟩
  have h : e∈newEdges a (S.predecessorNames i u) := new_edge_pays _ _ _ _ yes
  refine ⟨e,h,S.new_supply i u mode base extra a pick e h,?_⟩
  rw [old z zlive]
  unfold e Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

end State
end BHPT.SmallCore.BlockEligibility
