module
public import BHPT.AtomDecompJroot
public import BHPT.AtomDecompKlinks

@[expose] public section

/-! Place the true primary boundary first in reveal time. Reverse
sorting by distance in the *original tree* leaves the free graph,
the two actual contacts and all original vertex names unchanged. -/

namespace BHPT.AtomPrep.OriginalAtom
open Decomp
variable {T : Tree} {K : Nat} (A : OriginalAtom T K)

structure Origin (A : OriginalAtom T K) where
  name : Fin T.order
  inside : name∈A.free
  primary : Nat
  index : 0<A.fixed.length → primary<A.fixed.length
  atContact : ∀ h : primary<A.fixed.length, A.free.get (A.child ⟨primary,h⟩)=name

namespace Origin
variable {A} (R : A.Origin)

noncomputable def farther (p q : Fin T.order) :=
  decide (((routes T R.name).route q).length ≤ ((routes T R.name).route p).length)

noncomputable def listing := A.free.mergeSort R.farther

theorem same : R.listing.Perm A.free := List.mergeSort_perm _ _

theorem descending : R.listing.Pairwise (fun x y => R.farther x y=true) :=
  List.pairwise_mergeSort (le:=R.farther)
    (fun _ _ _ p q => decide_eq_true (Nat.le_trans (of_decide_eq_true q) (of_decide_eq_true p)))
    (fun x y => by simp [farther]; omega) A.free

theorem same_graph : T.graph.induce R.listing=T.graph.induce A.free := by
  have h : (fun e : Edge T.order => decide (e.low∈R.listing ∧ e.high∈R.listing)) =
      (fun e : Edge T.order => decide (e.low∈A.free ∧ e.high∈A.free)) := by
    funext e
    simp [R.same.mem_iff]
  unfold Graph.induce
  simp only [h]

noncomputable def sorted : OriginalAtom T K where
  free := R.listing
  fixed := A.fixed
  freeDistinct := R.same.symm.nodup A.freeDistinct
  fixedDistinct := A.fixedDistinct
  fresh x m := A.fresh x (R.same.mem_iff.mp m)
  positive := R.same.length_eq.symm ▸ A.positive
  small := R.same.length_eq.symm ▸ A.small
  boundary := A.boundary
  connected := by
    intro x a y b
    rw [R.same_graph]
    exact A.connected _ (R.same.mem_iff.mp a) _ (R.same.mem_iff.mp b)
  contact := by
    intro p h
    obtain ⟨x,m,r⟩ := A.contact p h
    exact ⟨_,R.same.mem_iff.mpr m,r⟩
  single p m _ a _ b := A.single _ m _ (R.same.mem_iff.mp a) _ (R.same.mem_iff.mp b)

theorem contact_eq (i : Fin A.fixed.length) :
    R.sorted.free.get (R.sorted.child i)=A.free.get (A.child i) :=
  R.sorted.child_exact i (R.same.mem_iff.mpr (A.free.get_mem _)) (A.child_adj i)

theorem ordered {i j : Fin R.sorted.free.length} (h : i.val<j.val) :
    ((routes T R.name).route (R.sorted.free.get j)).length ≤
      ((routes T R.name).route (R.sorted.free.get i)).length :=
  of_decide_eq_true (List.pairwise_iff_getElem.mp R.descending _ _ i.isLt j.isLt h)

theorem origin_last {x : Fin R.sorted.free.length} (eq : R.sorted.free.get x=R.name) :
    x.val+1=R.sorted.free.length := by
  have t := x.isLt
  by_cases q : x.val+1<R.sorted.free.length
  · let y : Fin R.sorted.free.length := ⟨x.val+1,q⟩
    have step := R.ordered (show x.val<y.val from Nat.lt_succ_self _)
    rw [eq] at step
    have m := all_below R.name (R.sorted.free.get y)
    have e := (routes T R.name).eq_depth m (Nat.le_antisymm
      ((routes T R.name).le_depth m) step)
    have xy := get_inj R.sorted.freeDistinct (eq.trans e)
    have lt : x.val<y.val := Nat.lt_succ_self _
    exact False.elim (Nat.ne_of_lt lt (congrArg Fin.val xy))
  · omega

theorem root_child (h : R.primary<A.fixed.length) :
    (R.sorted.child ⟨R.primary,h⟩).val+1=R.sorted.free.length :=
  R.origin_last ((R.contact_eq ⟨R.primary,h⟩).trans (R.atContact h))

theorem toward {x y : Fin R.sorted.free.length}
    (a : R.sorted.localGraph.Adj x y) (lt : x.val<y.val) :
    (routes T R.name).Child (R.sorted.free.get y) (R.sorted.free.get x) := by
  rcases (link_iff R.name).mpr (R.sorted.local_adj.mp a) with down|up
  · exact False.elim (Nat.not_lt_of_ge (R.ordered lt)
      ((routes T R.name).lt_depth ((routes T R.name).child_above down)))
  · exact up

theorem toward_unique {x y z : Fin R.sorted.free.length}
    (a : R.sorted.localGraph.Adj x y) (b : R.sorted.localGraph.Adj x z)
    (m : x.val<y.val) (n : x.val<z.val) : y=z :=
  get_inj R.sorted.freeDistinct ((routes T R.name).parent_unique (R.toward a m) (R.toward b n))

theorem next {x : Fin R.sorted.free.length} (lt : x.val+1<R.sorted.free.length) :
    ∃ y : Fin R.sorted.free.length, R.sorted.localGraph.Adj x y ∧ x.val<y.val := by
  have ne : R.sorted.free.get x≠R.name := fun e => Nat.ne_of_lt lt (R.origin_last e)
  have m : R.name∈R.sorted.free := R.same.mem_iff.mpr R.inside
  obtain ⟨p⟩ := R.sorted.connected _ m _ (R.sorted.free.get_mem x)
  obtain ⟨z,inPath,edge⟩ := route_parent T.graph R.name p.liftInduced ne
  have below : (routes T R.name).Under z (R.sorted.free.get x) := by
    change z∈graphRoute T.graph R.name (R.sorted.free.get x)
    rw [graph_route_eq _ _ _ T.acyclic p.liftInduced]
    exact inPath
  have s := (routes T R.name).lt_depth (show (routes T R.name).Above z (R.sorted.free.get x) from
    ⟨below,(Graph.adj_ne edge).symm⟩)
  have zIn := T.graph.inside_of_induced_walk R.sorted.free m p.isWalk z inPath
  obtain ⟨y,rfl⟩ := List.mem_iff_get.mp zIn
  refine ⟨y,R.sorted.local_adj.mpr edge,?_⟩
  rcases Nat.lt_trichotomy x.val y.val with l|e|h
  · exact l
  · exact False.elim (Graph.adj_ne edge (congrArg _ (Fin.ext e)))
  · exact False.elim (Nat.not_lt_of_ge (R.ordered h) s)

end Origin
end BHPT.AtomPrep.OriginalAtom
