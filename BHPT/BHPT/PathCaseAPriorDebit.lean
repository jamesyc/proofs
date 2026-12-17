module
public import BHPT.PathCaseAVolumeDebit

@[expose] public section

/-! Original prior edges are among skeleton pairs, the literal
pendant-pin interactions, or the at-most-two earlier contacts of
each new anchor. Count the pin mass once, not once per endpoint. -/
namespace BHPT.AtomPrep.AnchorTopology
open Decomp Binary Nibble
variable {T : Tree} {K : Nat} (D : AnchorTopology T K)

def priorArcBook : List (Orientation.Arc T.order) :=
  (D.skeleton.flatMap fun x => D.skeleton.map fun y=>Orientation.name (x,y)) ++
  (D.hubs.flatMap fun h => (D.pins h).map fun p=>Orientation.name (h,p)) ++
  (D.newOrder.flatMap fun a => (D.earlier a).map fun p=>Orientation.name (a,p))

theorem prior_arc_book_bound (sound : D.Sound) :
    D.priorArcBook.length≤D.skeleton.length*D.skeleton.length+D.pinSites.length+2*D.newOrder.length := by
  unfold priorArcBook
  simp only [List.length_append,List.length_flatMap,List.length_map,DegreeLedger.sum_map_const,
    AnchorTopology.pinSites]
  have x := sound.link_bound
  unfold AnchorTopology.linkCount at x
  omega

theorem prior_edge_in_book (sound : D.Sound) {e : Edge T.order}
    (mem : e∈T.graph.edges) (l : e.low∈D.anchors) (h : e.high∈D.anchors) :
    e.val∈D.priorArcBook := by
  have adj : T.graph.Adj e.low e.high := ⟨e,mem,.inl ⟨rfl,rfl⟩⟩
  have canon : Orientation.name (e.low,e.high)=e.val := by
    unfold Orientation.name
    exact ite_eq_left (Nat.le_of_lt e.property)
  have rev : Orientation.name (e.high,e.low)=e.val := (Orientation.name_swap (e.low,e.high)).trans canon
  have direct {x y : Fin T.order} (a : x∈D.newOrder) (p : D.Prior y x) (q : T.graph.Adj y x)
      (same : Orientation.name (x,y)=e.val) : e.val∈D.priorArcBook := by
    have m := (sound.directExact x y).mpr ⟨a,p,q⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr
      ⟨y,List.mem_append_left _ m,same⟩⟩)
  have pin {x y : Fin T.order} (a : x∈D.old) (px : x∉D.skeleton) (b : y∈D.old)
      (q : T.graph.Adj x y) (same : Orientation.name (y,x)=e.val) :
      e.val∈D.priorArcBook := by
    rcases List.mem_append.mp a with s|m
    · exact False.elim (px s)
    obtain ⟨z,zHub,xPin⟩ := List.mem_flatMap.mp m
    have yz := sound.pinsPendant z x xPin y b q
    subst y
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨z,zHub,List.mem_map.mpr ⟨x,xPin,same⟩⟩))
  rcases List.mem_append.mp l with lo|ln <;> rcases List.mem_append.mp h with ho|hn
  · by_cases ls : e.low∈D.skeleton
    · by_cases hs : e.high∈D.skeleton
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨e.low,ls,List.mem_map.mpr ⟨e.high,hs,canon⟩⟩))
      · exact pin ho hs lo (T.graph.adj_symm adj) canon
    · exact pin lo ls ho adj rev
  · exact direct hn (.inl lo) adj rev
  · exact direct ln (.inl ho) (T.graph.adj_symm adj) canon
  · rcases Nat.lt_trichotomy (D.newOrder.idxOf e.low) (D.newOrder.idxOf e.high) with lt|eq|gt
    · exact direct hn (.inr ⟨ln,lt⟩) adj rev
    · have x := List.idxOf_lt_length_of_mem ln
      have y := List.idxOf_lt_length_of_mem hn
      have k : D.newOrder[D.newOrder.idxOf e.low]=D.newOrder[D.newOrder.idxOf e.high] :=
        congrArg D.newOrder.get (show (⟨_,x⟩ : Fin D.newOrder.length)=⟨_,y⟩ from Fin.ext eq)
      exact False.elim (e.low_ne_high ((List.getElem_idxOf x).symm.trans (k.trans (List.getElem_idxOf y))))
    · exact direct ln (.inr ⟨hn,gt⟩) (T.graph.adj_symm adj) canon

end BHPT.AtomPrep.AnchorTopology

namespace BHPT.AtomPrep.AtomDecomposition
open Decomp Binary Nibble
variable {g K : Nat} {F : Family g} (D : AtomDecomposition F K)

def nonPinPriorPrice := Series (fun i => (D i).skeleton.length*(D i).skeleton.length+2*(D i).newOrder.length)

theorem prior_less_pins_le (sound : D.Sound) : D.prior.length≤D.pinMass+D.nonPinPriorPrice := by
  let S : List (AnchorPair F) := D.prior.map (fun o => ⟨o.1,o.2.val⟩)
  let U : List (AnchorPair F) := (List.finRange g).flatMap (fun i => ((D i).priorArcBook).map
    (fun e => Sigma.mk i e))
  have d : S.Nodup := by
    apply List.pairwise_map.mpr
    refine D.nd_prior.imp ?_
    intro a b neq eq
    apply neq
    obtain ⟨i,e⟩ := a
    obtain ⟨j,f⟩ := b
    have h : i=j := congrArg Sigma.fst eq
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2))
  have m : S⊆U := by
    intro z zM
    obtain ⟨o,om,rfl⟩ := List.mem_map.mp zM
    obtain ⟨edge,lo,hi⟩ := D.mem_prior.mp om
    exact List.mem_flatMap.mpr ⟨o.1,List.mem_finRange _,
      List.mem_map.mpr ⟨o.2.val,(D o.1).prior_edge_in_book (sound o.1) (Leaf.occurs_iff.mp edge) lo hi,rfl⟩⟩
  have size := d.length_le_of_subset m
  simp only [S,U,List.length_map,List.length_flatMap] at size
  apply Nat.le_trans size
  have e := DegreeLedger.sum_map_le (List.finRange g) (fun i => (D i).priorArcBook.length)
    (fun i => (D i).pinSites.length+((D i).skeleton.length*(D i).skeleton.length+2*(D i).newOrder.length))
    (fun i _=>Nat.le_trans ((D i).prior_arc_book_bound (sound i)) (by omega))
  rw [Graph.sum_map_add] at e
  simpa only [nonPinPriorPrice,pinMass,Series,List.finRange,List.map_ofFn,Function.comp_def] using e

end BHPT.AtomPrep.AtomDecomposition
