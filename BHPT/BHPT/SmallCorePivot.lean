module
public import BHPT.SmallCoreHighPlace

@[expose] public section

/-! Exact join between a giant's already chosen original bin label and
the separately placed high donor labels. Several guests may use the
same giant bin label; global uniqueness of high tips, not uniqueness of
the bin label, prevents a collision. -/
namespace BHPT.SmallCore

variable {m v : Nat} {F : Family m} {D : Nat}
variable {pivot : (i : Fin m) → Option (Fin (F i).order)}
variable {roots : (i : Fin m) → Fin (F i).order} {Y₀ Y₁ : List (Fin v)}

theorem HighPlacement.in_union {keep : (i : Fin m) → Fin (F i).order → Bool}
    (M : HighPlacement F D keep roots Y₀ Y₁)
    (s : {s // s∈highSites F D keep}) :
    M.image s ∈ Y₀++Y₁ := by
  have loc := M.donorSide s
  cases h : paletteOf roots s.val
  · exact List.mem_append.mpr (.inl (by simpa [h] using loc))
  · exact List.mem_append.mpr (.inr (by simpa [h] using loc))

structure PivotSpoke (F : Family m) (D : Nat)
    (pivot : (i : Fin m) → Option (Fin (F i).order)) where
  origin : Leaf.Occurrence F
  present : origin ∈ Leaf.occurrences F
  root : Fin (F origin.1).order
  fixed : pivot origin.1=some root
  rootEndpoint : endpoint origin.2 root
  tipHigh : (⟨origin.1,other root origin.2⟩ : Site F)∈highSites F D (keepNonpivot F pivot)

def PivotSpoke.tip (s : PivotSpoke F D pivot) : {s // s∈highSites F D (keepNonpivot F pivot)} :=
  ⟨⟨s.origin.1,other s.root s.origin.2⟩,s.tipHigh⟩

structure HighPivotPlacement (F : Family m) (D : Nat)
    (pivot : (i : Fin m) → Option (Fin (F i).order))
    (roots : (i : Fin m) → Fin (F i).order) (Y₀ Y₁ : List (Fin v)) where
  donor : HighPlacement F D (keepNonpivot F pivot) roots Y₀ Y₁
  bin : Fin m → Fin v
  separate : ∀ i r, pivot i=some r → bin i∉Y₀++Y₁

namespace HighPivotPlacement

variable (P : HighPivotPlacement F D pivot roots Y₀ Y₁)

theorem spoke_tip_ne (s : PivotSpoke F D pivot) : P.bin s.origin.1≠P.donor.image s.tip :=
  fun eq => P.separate s.origin.1 s.root s.fixed (eq.symm ▸ P.donor.in_union s.tip)

def paySpoke (s : PivotSpoke F D pivot) : Edge v :=
  Edge.ofDistinct (P.bin s.origin.1) (P.donor.image s.tip) (P.spoke_tip_ne s)

theorem spoke_available (R : Graph v) (s : PivotSpoke F D pivot)
    (fresh : ∀ x∈Y₀++Y₁, R.Adj (P.bin s.origin.1) x) :
    P.paySpoke s∈R.edges :=
  Graph.mem_edge_of_adj (P.spoke_tip_ne s) (fresh _ (P.donor.in_union s.tip))

private theorem original_of_tip (a b : PivotSpoke F D pivot) (eq : a.tip=b.tip) :
    a.origin=b.origin := by
  have loc := congrArg Subtype.val eq
  obtain ⟨⟨i,e⟩,he,r,hr,rr,re⟩ := a
  obtain ⟨⟨j,f⟩,hf,s,hs,ss,sf⟩ := b
  have ji : i=j := congrArg Sigma.fst loc
  subst j
  have rs : r=s := Option.some.inj (hr.symm.trans hs)
  subst s
  have others : other r e=other r f := eq_of_heq (Sigma.mk.inj loc).2
  have same : e=f := by
    calc
      e = Edge.ofDistinct r (other r e) (other_ne r e rr) := (other_recovers r e rr).symm
      _ = Edge.ofDistinct r (other r f) (other_ne r f ss) := by congr 1
      _ = f := other_recovers r f ss
  exact congrArg (fun f => (Sigma.mk i f : Leaf.Occurrence F)) same

theorem spoke_injective (a b : PivotSpoke F D pivot) (eq : P.paySpoke a=P.paySpoke b) :
    a.origin=b.origin := by
  have q : Orientation.name (P.bin a.origin.1,P.donor.image a.tip) =
      Orientation.name (P.bin b.origin.1,P.donor.image b.tip) := by
    have h := congrArg Subtype.val eq
    unfold paySpoke at h
    rwa [Leaf.name_ofDistinct,Leaf.name_ofDistinct] at h
  rcases Leaf.sorted_name_inj q with ⟨_,tip⟩ | ⟨cross,_⟩
  · exact original_of_tip a b (P.donor.injective tip)
  · exact False.elim (P.separate a.origin.1 _ a.fixed
      (cross.symm ▸ P.donor.in_union b.tip))

theorem high_and_spoke_disjoint (s : PivotSpoke F D pivot)
    (e : HighOriginalEdge F D (keepNonpivot F pivot)) :
    P.paySpoke s ≠ P.donor.payEdge e := by
  intro eq
  have q : Orientation.name (P.bin s.origin.1,P.donor.image s.tip) =
      Orientation.name (P.donor.image e.low,P.donor.image e.high) := by
    have h := congrArg Subtype.val eq
    unfold paySpoke HighPlacement.payEdge at h
    rwa [Leaf.name_ofDistinct,Leaf.name_ofDistinct] at h
  have banned := P.separate s.origin.1 _ s.fixed
  rcases Leaf.sorted_name_inj q with ⟨hit,_⟩ | ⟨hit,_⟩
  · exact banned (hit.symm ▸ P.donor.in_union e.low)
  · exact banned (hit.symm ▸ P.donor.in_union e.high)

end HighPivotPlacement

/-- Every original edge whose endpoints were both preplaced is exactly
one of the relevant two kinds: high-high or incident to the already
designated giant pivot. No two endpoints of one edge can be the
single pivot of the same guest. -/
theorem classify_preplaced_edge (o : Leaf.Occurrence F) (ho : o∈Leaf.occurrences F)
    (low : (⟨o.1,o.2.low⟩ : Site F)∈highSites F D (keepNonpivot F pivot) ∨
      pivot o.1=some o.2.low)
    (high : (⟨o.1,o.2.high⟩ : Site F)∈highSites F D (keepNonpivot F pivot) ∨
      pivot o.1=some o.2.high) :
    (∃ e : HighOriginalEdge F D (keepNonpivot F pivot), e.origin=o) ∨
      (∃ s : PivotSpoke F D pivot, s.origin=o) := by
  rcases low with l | l <;> rcases high with h | h
  · exact .inl ⟨⟨o,ho,l,h⟩,rfl⟩
  · refine .inr ⟨⟨o,ho,o.2.high,h,.inr rfl,?_⟩,rfl⟩
    simpa [other,o.2.low_ne_high.symm] using l
  · refine .inr ⟨⟨o,ho,o.2.low,l,.inl rfl,?_⟩,rfl⟩
    simpa [other] using h
  · exact False.elim (o.2.low_ne_high (Option.some.inj (l.symm.trans h)))

end BHPT.SmallCore
