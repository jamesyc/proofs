module
public import BHPT.AtomDecompBudget
public import BHPT.AtomAnchorPriorMask
public import BHPT.AtomAnchorLinkCaps

@[expose] public section

namespace BHPT.AtomPrep

open PinMerge
variable {T : Tree} {K v k : Nat}

def AnchorTopology.placedIDs (D : AnchorTopology T K) (k : Nat) : List (Fin T.order) :=
  D.old++D.newOrder.take k

def AnchorTopology.current (D : AnchorTopology T K) (k : Nat) (hk : k<D.newOrder.length) :
    Fin T.order := D.newOrder[k]

theorem AnchorTopology.current_index (D : AnchorTopology T K) (good : D.Sound)
    (k : Nat) (hk : k<D.newOrder.length) : D.newOrder.idxOf (D.current k hk)=k :=
  (good.newOrder_nodup D).idxOf_getElem k hk

theorem AnchorTopology.mem_taken_iff (D : AnchorTopology T K) (good : D.Sound)
    (k : Nat) (x : Fin T.order) :
    x∈D.newOrder.take k ↔ x∈D.newOrder ∧ D.newOrder.idxOf x<k := by
  constructor
  · intro m
    obtain ⟨j,jm,eq⟩ := List.mem_take_iff_getElem.mp m
    have jn := (Nat.lt_min.mp jm).2
    have e := (good.newOrder_nodup D).idxOf_getElem j jn
    rw [eq] at e
    exact ⟨List.mem_of_mem_take m,by omega⟩
  · rintro ⟨m,lt⟩
    have jn := List.idxOf_lt_length_of_mem m
    exact List.mem_take_iff_getElem.mpr ⟨_,Nat.lt_min.mpr ⟨lt,jn⟩,List.getElem_idxOf jn⟩

theorem AnchorTopology.no_future_in_prefix (D : AnchorTopology T K) (good : D.Sound)
    (k : Nat) (hk : k<D.newOrder.length) : D.current k hk∉D.placedIDs k := by
  intro m
  rcases List.mem_append.mp m with old|now
  · exact (List.nodup_append.mp good.anchorsDistinct).2.2 _ old _ (List.getElem_mem hk) rfl
  · have b := ((D.mem_taken_iff good k _).mp now).2
    rw [D.current_index good k hk] at b
    omega

theorem AnchorTopology.placed_succ (D : AnchorTopology T K) (k : Nat) (hk : k<D.newOrder.length) :
    D.placedIDs (k+1)=D.placedIDs k++[D.current k hk] := by
  rw [placedIDs,placedIDs,List.take_succ_eq_append_getElem hk,List.append_assoc,current]

theorem AnchorTopology.prior_is_placed (D : AnchorTopology T K) (good : D.Sound)
    (k : Nat) (hk : k<D.newOrder.length) {p : Fin T.order}
    (m : D.Prior p (D.current k hk)) : p∈D.placedIDs k := by
  rcases m with old|⟨seen,prior⟩
  · exact List.mem_append_left _ old
  · rw [D.current_index good k hk] at prior
    exact List.mem_append_right _ ((D.mem_taken_iff good k _).mpr ⟨seen,prior⟩)

theorem AnchorTopology.all_earlier_placed (D : AnchorTopology T K) (good : D.Sound)
    (k : Nat) (hk : k<D.newOrder.length) : D.earlier (D.current k hk)⊆D.placedIDs k :=
  fun _ p => D.prior_is_placed good k hk (good.earlier_prior D p)

theorem AnchorTopology.direct_predecessors_of_predecessors_placed (D : AnchorTopology T K)
    (good : D.Sound) (k : Nat) (hk : k<D.newOrder.length) :
    (D.earlier (D.current k hk)).flatMap D.direct ⊆ D.placedIDs k := by
  intro x m
  obtain ⟨p,pm,xm⟩ := List.mem_flatMap.mp m
  have pa := good.earlier_prior D pm
  have xp := (good.directExact p x).mp xm
  apply D.prior_is_placed good k hk
  rcases xp.2.1 with old|⟨new,lt⟩
  · exact .inl old
  · refine .inr ⟨new,?_⟩
    rcases pa with pOld|pNew
    · exact False.elim ((List.nodup_append.mp good.anchorsDistinct).2.2 p pOld p xp.1 rfl)
    · exact Nat.lt_trans lt pNew.2

/-- Images outside the completed prefix are not meaningful.
Only original IDs counted in the undertaken shots can serve as
predecessors or appear in the previously occupied slot list. -/
structure AnchorPrefix (D : AnchorTopology T K) (k v : Nat) where
  label : Fin T.order→Fin v
  injection : ∀ x∈D.placedIDs k,∀ y∈D.placedIDs k,label x=label y→x=y

def AnchorPrefix.placedLabels {D : AnchorTopology T K} (A : AnchorPrefix D k v) : List (Fin v) :=
  (D.placedIDs k).map A.label

def AnchorPrefix.directLabels {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (hk : k<D.newOrder.length) : List (Fin v) :=
  (D.direct (D.current k hk)).map A.label

def AnchorPrefix.earlierLabels {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (hk : k<D.newOrder.length) : List (Fin v) :=
  (D.earlier (D.current k hk)).map A.label

def AnchorPrefix.predecessorGuard {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (hk : k<D.newOrder.length) : List (Fin v) :=
  ((D.skeleton.filter fun p => decide (p∉D.hubs)).map A.label) ++ A.earlierLabels hk ++
    (((D.earlier (D.current k hk)).flatMap D.direct).map A.label)

theorem AnchorPrefix.earlier_labels_nodup {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (good : D.Sound) (hk : k<D.newOrder.length) : (A.earlierLabels hk).Nodup := by
  apply List.pairwise_map.mpr
  exact (good.earlierDistinct _).imp_of_mem (fun {x y} hx hy n h => n
    (A.injection x (D.all_earlier_placed good k hk hx) y (D.all_earlier_placed good k hk hy) h))

def AnchorPrefix.extend {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (good : D.Sound) (hk : k<D.newOrder.length) (u : Fin v) (fresh : u∉A.placedLabels) :
    AnchorPrefix D (k+1) v where
  label x := if x=D.current k hk then u else A.label x
  injection := by
    intro x hx y hy eq
    have new := D.no_future_in_prefix good k hk
    rw [D.placed_succ k hk,List.mem_append,List.mem_singleton] at hx hy
    rcases hx with hx|rfl <;> rcases hy with hy|rfl
    · have nx : x≠D.current k hk := fun e => new (e ▸ hx)
      have ny : y≠D.current k hk := fun e => new (e ▸ hy)
      simp only [ite_eq_right nx,ite_eq_right ny] at eq
      exact A.injection x hx y hy eq
    · have nx : x≠D.current k hk := fun e => new (e ▸ hx)
      simp only [ite_eq_right nx,ite_true] at eq
      exact False.elim (fresh (List.mem_map.mpr ⟨x,hx,eq⟩))
    · have ny : y≠D.current k hk := fun e => new (e ▸ hy)
      simp only [ite_eq_right ny,ite_true] at eq
      exact False.elim (fresh (List.mem_map.mpr ⟨y,hy,eq.symm⟩))
    · rfl

theorem AnchorPrefix.extend_keeps_old {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (good : D.Sound) (hk : k<D.newOrder.length) (u : Fin v) (fresh : u∉A.placedLabels)
    {x : Fin T.order} (hx : x∈D.placedIDs k) :
    (A.extend good hk u fresh).label x=A.label x := by
  have n := D.no_future_in_prefix good k hk
  have nx : x≠D.current k hk := fun e => n (e ▸ hx)
  simp only [AnchorPrefix.extend,ite_eq_right nx]

theorem AnchorPrefix.placed_from_slot_banks {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (old current : List (Fin v))
    (oldCover : ∀ x∈D.old,A.label x∈old)
    (currentCover : ∀ x∈D.newOrder.take k,A.label x∈current) :
    A.placedLabels ⊆ old++current := by
  intro u m
  obtain ⟨x,xm,eq⟩ := List.mem_map.mp m
  rcases List.mem_append.mp xm with xm|xm
  · exact List.mem_append_left _ (eq ▸ oldCover x xm)
  · exact List.mem_append_right _ (eq ▸ currentCover x xm)

end BHPT.AtomPrep
