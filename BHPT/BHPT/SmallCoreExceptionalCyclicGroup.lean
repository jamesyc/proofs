module
public import BHPT.SmallCoreExceptionalCyclicCut

@[expose] public section

namespace BHPT.SmallCore.ExceptionalCyclic
open Assisted

open Classical in
/-- Before the delayed donor-core insertions, embed the original
mutually independent auxiliary sites themselves at real cyclic
addresses. No valid edge of the original guest is discarded. -/
theorem seed_cyclic (T : Tree) (H : Graph w)
    (label : Fin m→Fin w) (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)
    (enough : J≤m) (i : Fin m) (site : Fin J→Fin T.order)
    (siteInj : ∀ ⦃a b⦄,site a=site b→a=b)
    (independent : ∀ a b,¬T.graph.Adj (site a) (site b)) :
    ∃ f : PartialEmbedding T.graph H ((List.finRange J).map site),
      ∀ j,f.image (site j)=label (shift enough i j) := by
  let g (u : Fin T.order) :=
    if h : ∃ j,site j=u then label (shift enough i (Classical.choose h)) else label i
  have good (j : Fin J) : g (site j)=label (shift enough i j) := by
    change (if h : ∃ j',site j'=site j then _ else _)=_
    have ex : ∃ a,site a=site j := ⟨j,rfl⟩
    rw [dite_eq_left ex]
    exact congrArg (fun a => label (shift enough i a)) (siteInj (Classical.choose_spec ex))
  refine ⟨⟨g,?_,?_⟩,good⟩
  · intro u v hu hv eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    rw [good a,good b] at eq
    exact congrArg site (shift_site_injective enough i (labelInj eq))
  · intro u v hu hv edges
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact False.elim (independent a b edges)

structure GroupCut (F : Family m) (A H : Graph w) (live : (i : Fin m)→List (Fin (F i).order))
    (f : (i : Fin m)→PartialEmbedding (F i).graph H (live i))
    (label : Fin m→Fin w) (head : Fin p→Fin w)
    (sites : (i : Fin m)→Fin J→Fin (F i).order) (jp : 0<J) where
  guest : (i : Fin m)→OriginalCyclicReceipt (A:=A) (f i) head (sites i) jp
  disjoint : ((List.finRange m).flatMap (fun i => (guest i).paid)).Nodup
  paidAll : ∀ e,e∈((List.finRange m).flatMap (fun i => (guest i).paid)) ↔
    ∃ x h,endpoint e (label x) ∧ endpoint e (head h)

private theorem cut_edge_owner {e : Edge w} {m p : Nat}
    (label : Fin m→Fin w) (head : Fin p→Fin w)
    (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)
    (headInj : ∀ ⦃a b⦄,head a=head b→a=b)
    (split : ∀ i j,label i≠head j)
    {x y : Fin m} {a b : Fin p}
    (hx : endpoint e (label x)) (ha : endpoint e (head a))
    (hy : endpoint e (label y)) (hb : endpoint e (head b)) :
    x=y ∧ a=b := by
  rcases hx with hx|hx <;> rcases ha with ha|ha <;>
    rcases hy with hy|hy <;> rcases hb with hb|hb
  all_goals first
    | exact False.elim (split x a (hx.trans ha.symm))
    | exact False.elim (split x b (hx.trans hb.symm))
    | exact False.elim (split y a (hy.trans ha.symm))
    | exact False.elim (split y b (hy.trans hb.symm))
    | exact ⟨labelInj (hx.trans hy.symm),headInj (ha.trans hb.symm)⟩

open Classical in
/-- Direct integral cyclic cut: exactly one actual original guest
pays each edge of the full cut, not just a fractional supply claim. -/
theorem pay_cyclic_group (F : Family m) (A H : Graph w)
    (live : (i : Fin m)→List (Fin (F i).order))
    (f : (i : Fin m)→PartialEmbedding (F i).graph H (live i))
    (label : Fin m→Fin w) (head : Fin p→Fin w)
    (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)
    (headInj : ∀ ⦃a b⦄,head a=head b→a=b)
    (split : ∀ i j,label i≠head j)
    (sites : (i : Fin m)→Fin J→Fin (F i).order)
    (siteInj : ∀ i,∀ ⦃a b⦄,sites i a=sites i b→a=b)
    (enough : J≤m) (jp : 0<J) (cap : Nat) (room : p≤J*cap)
    (pile : ∀ i j,cap≤(freeTips (F i) (live i) (sites i j)).length)
    (old : ∀ i j,sites i j∈live i)
    (seed : ∀ i j,(f i).image (sites i j)=label (shift enough i j))
    (unseen : ∀ i h,head h∉(live i).map (f i).image)
    (fresh : ∀ i h,A.Adj (label (shift enough i (phase jp h))) (head h))
    (ambient : A.edges⊆H.edges) :
    Nonempty (GroupCut F A H live f label head sites jp) := by
  let P (i : Fin m) := Classical.choice (pay_one_cyclic (f:=f i) head headInj (sites i)
    (siteInj i) jp room (pile i) (old i) (unseen i)
    (fun h => (seed i (phase jp h)).symm ▸ fresh i h) ambient)
  refine ⟨⟨P,?_,?_⟩⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (P i).paidND,?_⟩
    apply (List.nodup_finRange m).imp
    intro i k ne e em g gm eq
    subst g
    obtain ⟨a,lu,la⟩ := (P i).exactEdges _ |>.mp em
    obtain ⟨b,ru,rb⟩ := (P k).exactEdges _ |>.mp gm
    rw [seed] at lu ru
    have z := cut_edge_owner label head labelInj headInj split lu la ru rb
    have id := z.2
    subst b
    exact ne (shift_guest_injective enough _ z.1)
  · intro e
    constructor
    · intro h
      obtain ⟨i,_,em⟩ := List.mem_flatMap.mp h
      obtain ⟨a,l,r⟩ := (P i).exactEdges _ |>.mp em
      rw [seed] at l
      exact ⟨shift enough i (phase jp a),a,l,r⟩
    · rintro ⟨x,a,hx,ha⟩
      let i := unshift enough x (phase jp a)
      refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,(P i).exactEdges _ |>.mpr ⟨a,?_,ha⟩⟩
      rw [seed,shift_left_inverse]
      exact hx

end BHPT.SmallCore.ExceptionalCyclic
