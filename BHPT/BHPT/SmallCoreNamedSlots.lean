module
public import BHPT.SmallCoreNamedRoster

@[expose] public section

/-!
Expand a paid block back through the precise wedge maps.  At a far slot the
row is *all* original occupants; at a near slot it is just the first tree,
leaving every extra in the fringe.  This distinction is needed both for the
pointwise embedding and for the terminal count.
-/
namespace BHPT.SmallCore.Regular
variable {F : Family g} {G : Family b}

theorem TreeBill.nodup (T : Tree) (f : Edge.Embedding T.order w) :
    (TreeBill T f).Nodup :=
  List.pairwise_map.mpr (T.graph.nodup.imp (fun ne e => ne (Leaf.map_edge_inj f (Subtype.ext e))))

theorem roster_perm {L M : List α} (l : L.Nodup) (m : M.Nodup)
    (sub : L ⊆ M) (count : L.length=M.length) : L.Perm M := by
  classical
  apply (List.perm_ext_iff_of_nodup l m).mpr
  intro x
  refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction
  intro miss
  have strict : L⊆M.erase x := by
    intro y hy
    have ne : y ≠ x := fun e => miss (e ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (sub hy)
  have small := l.length_le_of_subset strict
  rw [List.length_erase_of_mem h] at small
  have := List.length_pos_of_mem h
  omega

private def liftMap (r : Refinement F G) (i : Fin g) {x : Fin b} (h : r.target i=x) :
    Edge.Embedding (F i).order (G x).order := h ▸ r.embed i

private theorem lift_law (r : Refinement F G) (i : Fin g) {x : Fin b} (h : r.target i=x)
    (e : Edge (F i).order) :
    (⟨x,Edge.map (liftMap r i h) e⟩ : Leaf.Occurrence G)=r.occurrence ⟨i,e⟩ := by
  subst x
  rfl

theorem refinement_bill (r : Refinement F G) (x : Fin b) (L : List (Fin g))
    (nd : L.Nodup) (row : ∀ i∈L,r.target i=x) (full : mass L (sizes F)=(G x).size)
    {bill : List (Orientation.Arc w)} (ok : Realizes (G x) bill) :
    NamedRoster F L bill := by
  obtain ⟨f,rfl⟩ := ok
  let φ (i : Fin g) (h : r.target i=x) := GuestEmbedding.comp (liftMap r i h) f
  let a (i : Fin g) := if h : r.target i=x then TreeBill (F i) (φ i h) else []
  have bill_eq {i : Fin g} (h : i∈L) : a i=TreeBill (F i) (φ i (row i h)) :=
    dite_eq_left (row i h)
  have realized (i : Fin g) (h : i∈L) : Realizes (F i) (a i) := ⟨φ i (row i h),(bill_eq h).symm⟩
  have pay : NamedRoster F L (L.flatMap a) := ⟨a,realized,.rfl⟩
  refine pay.permute .rfl (roster_perm ?_ (TreeBill.nodup _ _) ?_ ?_)
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i h => by rw [bill_eq h]; exact TreeBill.nodup _ _,?_⟩
    apply nd.imp_of_mem
    intro i j hi hj ne u hu v hv eq
    rw [bill_eq hi] at hu
    rw [bill_eq hj] at hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have pair : Edge.map (φ i (row i hi)) s=Edge.map (φ j (row j hj)) t := Subtype.ext eq
    unfold φ at pair
    rw [GuestEmbedding.map_comp,GuestEmbedding.map_comp] at pair
    have same : r.occurrence ⟨i,s⟩=r.occurrence ⟨j,t⟩ := by
      rw [←lift_law r i (row i hi),←lift_law r j (row j hj),Leaf.map_edge_inj f pair]
    exact ne (congrArg Sigma.fst (r.separate (Leaf.occurs_iff.mpr hs)
      (Leaf.occurs_iff.mpr ht) same))
  · intro u hu
    obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hu
    rw [bill_eq hi] at hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    have inside : (⟨x,Edge.map (liftMap r i (row i hi)) s⟩ : Leaf.Occurrence G)∈Leaf.occurrences G := by
      rw [lift_law]
      exact r.mem_occurrence (Leaf.occurs_iff.mpr hs)
    refine List.mem_map.mpr ⟨_,Leaf.occurs_iff.mp inside,?_⟩
    unfold φ
    rw [GuestEmbedding.map_comp]
  · rw [pay.pay_length,TreeBill.length,full]

structure RosterSource (F : Family g) (G : Family b) where
  bin : Fin b → List (Fin g)
  extras : List (Fin g)
  all : ((List.finRange b).flatMap bin++extras).Perm (List.finRange g)
  count : ∀ x,mass (bin x) (sizes F)=(G x).size
  expand : ∀ {w} (x : Fin b) {bill : List (Orientation.Arc w)},Realizes (G x) bill → NamedRoster F (bin x) bill

namespace RosterSource

def far {a : Fin g→Fin b} (M : Merged F a) : RosterSource F M.family where
  bin x := (List.finRange g).filter (fun i => decide (a i=x))
  extras := []
  all := by
    rw [List.append_nil]
    apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange _)).mpr
    · intro i
      simp
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun _ _ => (List.nodup_finRange _).filter _,?_⟩
      apply (List.nodup_finRange _).imp
      intro x y ne i hi j hj eq
      subst j
      exact ne ((of_decide_eq_true (List.mem_filter.mp hi).2).symm.trans
        (of_decide_eq_true (List.mem_filter.mp hj).2))
  count := by
    intro x
    rw [M.edges,mass,DegreeLedger.sum_filter_as_weight]
    simp only [decide_eq_true_eq,binLoad,Series,List.finRange,List.map_ofFn,Function.comp_def,sizes]
  expand := by
    intro w x bill ok
    apply refinement_bill M.map x _ ((List.nodup_finRange _).filter _) _ _ ok
    · intro i hi
      rw [M.named]
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    · rw [M.edges,mass,DegreeLedger.sum_filter_as_weight]
      simp only [decide_eq_true_eq,binLoad,Series,List.finRange,List.map_ofFn,Function.comp_def,sizes]

def near {m : Nat} (W : FirstRoster (sizes F) m) : RosterSource F (primary F W) where
  bin x := [W.first x]
  extras := W.extras
  all := by
    have a : ∀ L : List (Fin (m+1)),L.flatMap (fun x => [W.first x])=L.map W.first := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih => rw [List.flatMap_cons,ih]; rfl
    rw [a]
    exact W.first_extra_perm
  count := by intro x; change sizes F (W.first x)+0=_; rfl
  expand := by
    intro w x bill ok
    exact ⟨fun _ => bill,by
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact ok,by simp⟩

theorem apply {L : List (Fin b)} {A : List (Orientation.Arc w)} (r : RosterSource F G)
    (nd : (L.flatMap r.bin).Nodup) (p : NamedRoster G L A) :
    NamedRoster F (L.flatMap r.bin) A := by
  obtain ⟨bill,ok,h⟩ := p
  exact (NamedRoster.of_blocks r.bin bill nd (fun i hi => r.expand i (ok i hi))).permute .rfl h

end RosterSource
end BHPT.SmallCore.Regular
