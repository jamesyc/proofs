module
public import BHPT.AtomAnchorPreparedRun
public import BHPT.AtomDecompKfamily

@[expose] public section

/-! Upper charge on every current physical link ledger. A prior
occurrence spends only the intrinsic edge-degree stock of its
original endpoints. Temporary repeated pairs are not collapsed. -/
namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

def chronologicalLinks (P : FamilyAnchorState D v O E) : List (AnchorPair F) :=
  (List.finRange g).flatMap fun i =>
    ((D i).newOrder.take (P.A i).1).flatMap fun a => ((D i).earlier a).map (fun p => ⟨i,(a,p)⟩)

theorem chronological_mem (P : FamilyAnchorState D v O E) (b : AnchorPair F) :
    b∈P.chronologicalLinks↔P.Act b := by
  obtain ⟨i,a,p⟩ := b
  constructor
  · intro m
    obtain ⟨j,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp m
    obtain ⟨q,hq,e⟩ := List.mem_map.mp m
    cases e
    exact ⟨hc,hq⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨a,h.1,List.mem_map.mpr ⟨p,h.2,rfl⟩⟩⟩

theorem chronological_nd (P : FamilyAnchorState D v O E) (good : D.Sound) :
    P.chronologicalLinks.Nodup := by
  unfold chronologicalLinks
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro a _
      apply List.pairwise_map.mpr
      exact ((good i).earlierDistinct a).imp (fun {p q} ne h => by
        have t : (a,p)=(a,q) := eq_of_heq (Sigma.mk.inj h).2
        exact ne (congrArg Prod.snd t))
    · apply (((good i).newOrder_nodup _).take).imp
      intro a b ne x xm y ym h
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp xm
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ym
      have t : (a,p)=(b,q) := eq_of_heq (Sigma.mk.inj h).2
      exact ne (congrArg Prod.fst t)
  · apply (List.nodup_finRange g).imp
    intro i j ne x xm y ym e
    obtain ⟨a,_,xm⟩ := List.mem_flatMap.mp xm
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨b,_,ym⟩ := List.mem_flatMap.mp ym
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ym
    exact ne (congrArg Sigma.fst e)

structure LinkHistory.Original {P : FamilyAnchorState D v O E} (H : P.LinkHistory) : Prop where
  unique : (H.book.map Prod.fst).Nodup
  names : ∀ u∈H.book,P.Act u.1 ∧ u.2.val=P.pairName u.1

theorem LinkHistory.original_perm {P : FamilyAnchorState D v O E} (H : P.LinkHistory)
    (ok : H.Original) (good : D.Sound) : (H.book.map Prod.fst).Perm P.chronologicalLinks := by
  apply (List.perm_ext_iff_of_nodup ok.unique (P.chronological_nd good)).mpr
  intro b
  rw [P.chronological_mem]
  constructor
  · intro m
    obtain ⟨u,hm,rfl⟩ := List.mem_map.mp m
    exact (ok.names _ hm).1
  · intro hm
    obtain ⟨e,h,_⟩ := H.covers b hm
    exact List.mem_map.mpr ⟨(b,e),h,rfl⟩

theorem LinkHistory.original_advance {P : FamilyAnchorState D v O E}
    {H : P.LinkHistory} (good : D.Sound) (ok : H.Original)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (H.advance good i R).Original := by
  let a := (D i).current (P.A i).1 hk
  have sources : (P.linkStep i R).map Prod.fst=((D i).earlier a).map (fun q => ⟨i,(a,q)⟩) := by
    unfold linkStep AtomDecomposition.linkBlock
    simp only [List.map_map,Function.comp_def]
    change (((D i).earlier a).attach.map (fun p => (⟨i,(a,p.val)⟩ : AnchorPair F)))=_
    rw [show (fun p : {x // x∈(D i).earlier a} => (⟨i,(a,p.val)⟩ : AnchorPair F)) =
        (fun p => ⟨i,(a,p)⟩) ∘ Subtype.val from rfl,←List.map_map,List.attach_map_subtype_val]
  have noNow : a∉(D i).newOrder.take (P.A i).1 :=
    fun m => (D i).no_future_in_prefix (good i) _ hk (List.mem_append_right _ m)
  refine ⟨?_,?_⟩
  · change ((H.book++P.linkStep i R).map Prod.fst).Nodup
    rw [List.map_append,sources]
    refine List.nodup_append.mpr ⟨ok.unique,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply ((good i).earlierDistinct a).imp
      intro p q ne h
      change (⟨i,(a,p)⟩ : AnchorPair F)=⟨i,(a,q)⟩ at h
      exact ne (congrArg Prod.snd (show (a,p)=(a,q) from eq_of_heq (Sigma.mk.inj h).2))
    · intro old m b bm same
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp bm
      obtain ⟨e,em,eq⟩ := List.mem_map.mp m
      have t : e.1=⟨i,(a,q)⟩ := eq.trans same
      have x := (ok.names e em).1
      rw [t] at x
      exact noNow x.1
  · intro u m
    change u∈H.book++P.linkStep i R at m
    rcases List.mem_append.mp m with prev|new
    · obtain ⟨solid,im⟩ := ok.names u prev
      exact ⟨P.old_act good i R solid,im.trans (P.old_pairName good i R solid).symm⟩
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp new
      have m : q.val∈(D i).earlier a := q.property
      refine ⟨⟨?_,m⟩,?_⟩
      · change a∈(D i).newOrder.take (extendGuest P.A i (R.nextPrefix (good i)) i).1
        rw [extend_guest_self,List.take_succ_eq_append_getElem hk]
        exact List.mem_append_right _ (by simp [a,AnchorTopology.current])
      · let ne := R.earlierNe (P.label i q.val) (List.mem_map.mpr ⟨q.val,m,rfl⟩)
        change (Edge.ofDistinct (P.label i q.val) R.site ne).val=(P.advance good i R).pairName ⟨i,(a,q.val)⟩
        rw [Leaf.name_ofDistinct,P.new_pairName good i R m]

end BHPT.AtomPrep.FamilyAnchorState
