module
public import BHPT.SmallCoreHeavyOffsets
public import BHPT.SmallCorePartial

@[expose] public section

/-! Materialize those offsets on original tree vertices. The reserve
operates on all heavy pairs, so original core edges are a legal subset. -/
namespace BHPT.SmallCore.Heavy

variable {b r : Nat} {F : Family b}

structure Roster (F : Family b) (r : Nat) where
  count : Fin b→Nat
  bounded : ∀ i,count i≤r
  site : ∀ i,Fin (count i)→Fin (F i).order
  siteInj : ∀ i {j k},site i j=site i k→j=k

namespace Roster
variable (R : Roster F r) (size : 2^r≤b)

def role (i : Fin b) (j : Fin (R.count i)) : Fin r := ⟨j.val,Nat.lt_of_lt_of_le j.isLt (R.bounded i)⟩

theorem role_inj (i : Fin b) {j k : Fin (R.count i)} (eq : R.role i j=R.role i k) : j=k :=
  Fin.ext (congrArg (fun t : Fin r => t.val) eq)

def selected (i : Fin b) : List (Fin (F i).order) := (List.finRange (R.count i)).map (R.site i)

theorem selected_nodup (i : Fin b) : (R.selected i).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (R.siteInj i eq)))

def host (i : Fin b) (j : Fin (R.count i)) : Fin b := translated size i (R.role i j)

def hostEmbedding (i : Fin b) : Edge.Embedding (R.count i) b :=
  ⟨R.host size i,fun eq => R.role_inj i (translate_role_inj size i eq)⟩

noncomputable def actualImage (i : Fin b) (v : Fin (F i).order) : Fin b := by
  classical
  exact if h : ∃ j,R.site i j=v then R.host size i (Classical.choose h) else i

theorem actualImage_site (i : Fin b) (j : Fin (R.count i)) :
    R.actualImage size i (R.site i j)=R.host size i j := by
  classical
  have yes : ∃ k,R.site i k=R.site i j := ⟨j,rfl⟩
  unfold actualImage
  rw [dite_eq_left yes,R.siteInj i (Classical.choose_spec yes)]

noncomputable def partialEmbed (i : Fin b) :
    PartialEmbedding (F i).graph (Edge.graphComplete b) (R.selected i) where
  image := R.actualImage size i
  injectiveOn := by
    intro x y xm ym eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ym
    rw [R.actualImage_site size,R.actualImage_site size] at eq
    exact congrArg (R.site i) ((R.hostEmbedding size i).injective eq)
  adjacent := by
    intro x y xm ym adj
    apply Graph.adj_complete.mpr
    intro eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ym
    rw [R.actualImage_site size,R.actualImage_site size] at eq
    have e := (R.hostEmbedding size i).injective eq
    exact (F i).graph.adj_irrefl _ (e ▸ adj)

noncomputable def heavyHosts (i : Fin b) : List (Fin b) :=
  (R.selected i).map (R.actualImage size i)

theorem no_mutual_heavy (i k : Fin b) (ik : k∈R.heavyHosts size i) (ki : i∈R.heavyHosts size k) :
    i=k := by
  obtain ⟨u,um,uh⟩ := List.mem_map.mp ik
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp um
  obtain ⟨v,vm,vh⟩ := List.mem_map.mp ki
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp vm
  rw [R.actualImage_site size] at uh vh
  exact no_reciprocity size (R.role i j) (R.role k t) uh vh

def reserve (i : Fin b) : List (Edge b) :=
  (Edge.complete (R.count i)).map (Edge.map (R.hostEmbedding size i))

theorem live_pair_owner {i k : Fin b} (e : Edge (R.count i)) (f : Edge (R.count k))
    (eq : Edge.map (R.hostEmbedding size i) e=Edge.map (R.hostEmbedding size k) f) :
    i=k := by
  have e' : (R.role i e.low).val<(R.role i e.high).val := e.property
  have f' : (R.role k f.low).val<(R.role k f.high).val := f.property
  unfold Edge.map Edge.ofDistinct at eq
  split at eq <;> split at eq
  all_goals
    have q := congrArg Subtype.val eq
    have L := congrArg Prod.fst q
    have H := congrArg Prod.snd q
  · exact (ordered_pair_owner size e' f' L H).1
  · exact False.elim (no_reversed_pair size e' f' L H)
  · exact False.elim (no_reversed_pair size e' f' H L)
  · exact (ordered_pair_owner size e' f' H L).1

theorem reserve_disjoint {i k : Fin b} {e : Edge b}
    (ih : e∈R.reserve size i) (kh : e∈R.reserve size k) : i=k := by
  obtain ⟨a,_,ah⟩ := List.mem_map.mp ih
  obtain ⟨c,_,ch⟩ := List.mem_map.mp kh
  exact R.live_pair_owner size a c (ah.trans ch.symm)

theorem reserve_contains_actual_edge (i : Fin b) {x y : Fin (F i).order}
    (xm : x∈R.selected i) (ym : y∈R.selected i) (adj : (F i).graph.Adj x y) :
    ∃ e∈R.reserve size i, (R.actualImage size i x=e.low ∧ R.actualImage size i y=e.high) ∨
      (R.actualImage size i x=e.high ∧ R.actualImage size i y=e.low) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp xm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ym
  have ne : j≠k := fun h => (F i).graph.adj_irrefl _ (h ▸ adj)
  let f := Edge.ofDistinct j k ne
  let e := Edge.map (R.hostEmbedding size i) f
  refine ⟨e,List.mem_map.mpr ⟨f,Edge.mem_complete f,rfl⟩,?_⟩
  rw [R.actualImage_site size,R.actualImage_site size]
  unfold e Edge.map f Edge.ofDistinct
  split <;> split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

end Roster
end BHPT.SmallCore.Heavy
