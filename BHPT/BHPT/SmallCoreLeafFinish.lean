module
public import BHPT.SmallCoreLeafPlan
public import BHPT.LeafPacking
public import BHPT.SmallCoreGiantLeaves

@[expose] public section

/-! Native family rejoin for an exact residual leaf bill. Unlike a
request-key lookup, an original leaf ID distinguishes the many leaves
that may share both their guest and their parent. -/
namespace BHPT.SmallCore.MultiLeaf

open Binary

variable {F : Family m} {H : Graph w} (P : Frames F H)

def retained (o : Leaf.Occurrence F) : Bool :=
  decide (o.2.low∈(P o.1).live ∧ o.2.high∈(P o.1).live)

theorem retained_spec {o : Leaf.Occurrence F} :
    retained P o=true ↔ o.2.low∈(P o.1).live ∧ o.2.high∈(P o.1).live := by
  simp [retained]

def oldName (o : Leaf.Occurrence F) : Orientation.Arc w :=
  Orientation.name ((P o.1).placed.image o.2.low,(P o.1).placed.image o.2.high)

def oldNames : List (Orientation.Arc w) :=
  ((Leaf.occurrences F).filter (retained P)).map (oldName P)

variable {R : Graph w} {allowed : Fin (tape P).length→List (Fin w)}
variable (B : BipartiteCopies.LeafBill (copies P) R allowed) (inside : R.edges⊆H.edges)
variable (unused : ∀ i (x : {x : Fin (F i).order // x∈(P i).pending}), ∀ y∈(P i).live,
      headFor P B i x≠(P i).placed.image y)

theorem map_live {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).live) :
    (originalEmbeddings P B inside unused i).toFun x=(P i).placed.image x :=
  (P i).image_live (headFor P B i) h

theorem map_pending {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).pending) :
    (originalEmbeddings P B inside unused i).toFun x=B.head (identify P h) :=
  (P i).image_pending (headFor P B i) h

noncomputable def finalName (o : Leaf.Occurrence F) : Orientation.Arc w :=
  (Edge.map (originalEmbeddings P B inside unused o.1) o.2).val

theorem finalName_old {o : Leaf.Occurrence F} (h : retained P o=true) :
    finalName P B inside unused o=oldName P o := by
  obtain ⟨left,right⟩ := (retained_spec P).mp h
  unfold finalName oldName Edge.map
  rw [Leaf.name_ofDistinct,map_live P B inside unused left,map_live P B inside unused right]

/-- Any native original incident edge at a pending leaf is its unique
parent edge. Distinct leaves may still have the same parent. -/
theorem pending_original_edge_unique {i : Fin m} {x : Fin (F i).order}
    (hx : x∈(P i).pending) {e f : Edge (F i).order}
    (he : e∈(F i).graph.edges) (hf : f∈(F i).graph.edges)
    (xe : endpoint e x) (xf : endpoint f x) : e=f := by
  let G := (F i).graph
  have eS : e∈spokes G x := (mem_spokes G x e).mpr ⟨he,xe⟩
  have fS : f∈spokes G x := (mem_spokes G x f).mpr ⟨hf,xf⟩
  have eo := (P i).onlyParent x hx _ (spoke_other_neighbor G x eS)
  have fo := (P i).onlyParent x hx _ (spoke_other_neighbor G x fS)
  exact same_other_of_spokes G x eS fS (eo.trans fo.symm)

/-- A nonretained native original edge maps to the physical bill of
its actual pending leaf, not a ticket chosen by the guest/parent key. -/
theorem finalName_leaf {o : Leaf.Occurrence F} (h : o∈Leaf.occurrences F)
    (nonretained : retained P o≠true) :
    ∃ x : Fin (F o.1).order, ∃ hx : x∈(P o.1).pending, endpoint o.2 x ∧
      finalName P B inside unused o=(B.physical (identify P hx)).val := by
  obtain ⟨i,e⟩ := o
  have hed := Leaf.occurs_iff.mp h
  have forward : (F i).graph.Adj e.low e.high := ⟨e,hed,.inl ⟨rfl,rfl⟩⟩
  rcases (P i).cover e.low with low | pend
  · rcases (P i).cover e.high with high | pend
    · exact False.elim (nonretained ((retained_spec P).mpr ⟨low,high⟩))
    · refine ⟨e.high,pend,.inr rfl,?_⟩
      have parent := (P i).onlyParent e.high pend e.low ((F i).graph.adj_symm forward)
      have tail : (copies P).right (identify P pend)=(P i).placed.image e.low :=
        (copies_tail P pend).trans (congrArg (P i).placed.image parent.symm)
      unfold finalName Edge.map BipartiteCopies.LeafBill.physical
      rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct,map_live P B inside unused low,
        map_pending P B inside unused pend,tail]
  · refine ⟨e.low,pend,.inl rfl,?_⟩
    have parent := (P i).onlyParent e.low pend e.high forward
    have high : e.high∈(P i).live := parent.symm ▸ (P i).parentLive e.low pend
    have tail : (copies P).right (identify P pend)=(P i).placed.image e.high :=
      (copies_tail P pend).trans (congrArg (P i).placed.image parent.symm)
    unfold finalName Edge.map BipartiteCopies.LeafBill.physical
    rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct,map_live P B inside unused high,
      map_pending P B inside unused pend,tail]
    exact Orientation.name_swap ((P i).placed.image e.high,B.head (identify P pend))

theorem copy_of_occurrence_injective {a b : Leaf.Occurrence F}
    (ha : a∈Leaf.occurrences F) (hb : b∈Leaf.occurrences F)
    {x : Fin (F a.1).order} {y : Fin (F b.1).order}
    (hx : x∈(P a.1).pending) (hy : y∈(P b.1).pending)
    (xa : endpoint a.2 x) (yb : endpoint b.2 y)
    (same : identify P hx=identify P hy) : a=b := by
  have site : (⟨a.1,x⟩ : Site F)=⟨b.1,y⟩ :=
    (identify_site P hx).symm.trans ((congrArg (atCopy P) same).trans (identify_site P hy))
  obtain ⟨i,e⟩ := a
  obtain ⟨j,g⟩ := b
  have eq : i=j := congrArg Sigma.fst site
  subst j
  have xy : x=y := eq_of_heq (Sigma.mk.inj site).2
  subst y
  have he : e∈(F i).graph.edges := (Leaf.occurs_iff (o:=⟨i,e⟩)).mp ha
  have hf : g∈(F i).graph.edges := (Leaf.occurs_iff (o:=⟨i,g⟩)).mp hb
  have eq := pending_original_edge_unique P hx he hf xa yb
  exact congrArg (fun e => (⟨i,e⟩ : Leaf.Occurrence F)) eq

/-- Fully native family packing. The only edge-disjointness inputs
are the actual old core ledger and its separation from the fresh
physical bill. The supplied leaf maps are proved disjoint internally. -/
theorem finish {n : Nat} {F : Family m} {H : Graph (hostOrder n)} (P : Frames F H)
    {R : Graph (hostOrder n)} {allowed : Fin (tape P).length→List (Fin (hostOrder n))}
    (B : BipartiteCopies.LeafBill (copies P) R allowed) (inside : R.edges⊆H.edges)
    (unused : ∀ i (x : {x : Fin (F i).order // x∈(P i).pending}), ∀ y∈(P i).live,
      headFor P B i x≠(P i).placed.image y)
    (oldDistinct : (oldNames P).Nodup)
    (restartDisjoint : ∀ e∈oldNames P, ∀ j, e≠(B.physical j).val) :
    Nonempty (Packing n F) := by
  classical
  let emb := originalEmbeddings P B inside unused
  let name := finalName P B inside unused
  have freshInj {a b : Leaf.Occurrence F} (ha : a∈Leaf.occurrences F) (hb : b∈Leaf.occurrences F)
      (same : Edge.map (emb a.1) a.2=Edge.map (emb b.1) b.2) : a=b := by
    have names : name a=name b := congrArg Subtype.val same
    have old (o : Leaf.Occurrence F) (ho : o∈Leaf.occurrences F) (r : retained P o=true) :
        oldName P o∈oldNames P := List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨ho,r⟩,rfl⟩
    by_cases rA : retained P a=true <;> by_cases rB : retained P b=true
    · exact eq_of_nodup_key _ _ oldDistinct
        (List.mem_filter.mpr ⟨ha,rA⟩) (List.mem_filter.mpr ⟨hb,rB⟩)
        ((finalName_old P B inside unused rA).symm.trans
          (names.trans (finalName_old P B inside unused rB)))
    · obtain ⟨x,hx,_,physical⟩ := finalName_leaf P B inside unused hb rB
      exact False.elim (restartDisjoint (oldName P a) (old a ha rA) (identify P hx)
        ((finalName_old P B inside unused rA).symm.trans (names.trans physical)))
    · obtain ⟨x,hx,_,physical⟩ := finalName_leaf P B inside unused ha rA
      exact False.elim (restartDisjoint (oldName P b) (old b hb rB) (identify P hx)
        ((finalName_old P B inside unused rB).symm.trans (names.symm.trans physical)))
    · obtain ⟨x,hx,xa,physicalA⟩ := finalName_leaf P B inside unused ha rA
      obtain ⟨y,hy,yb,physicalB⟩ := finalName_leaf P B inside unused hb rB
      have bill := B.physical_injective (Subtype.ext (physicalA.symm.trans (names.trans physicalB)))
      exact copy_of_occurrence_injective P ha hb hx hy xa yb bill
  refine ⟨⟨emb,?_⟩⟩
  rw [←Leaf.map_occurrences emb]
  exact nodup_key_of_injective_on _ _ (Leaf.occurrences_unique F) freshInj

end BHPT.SmallCore.MultiLeaf
