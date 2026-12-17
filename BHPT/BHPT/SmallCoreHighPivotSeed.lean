module
public import BHPT.SmallCorePivot
public import BHPT.SmallCoreForestPay

@[expose] public section

/-! Plant the genuine high vertices and giant pivots, then read every
paid edge back to the exact original high-high edge or pivot spoke. -/
namespace BHPT.SmallCore.HighPivotPlacement
variable {F : Family m} {D v : Nat} {pivot : (i : Fin m)→Option (Fin (F i).order)}
  {roots : (i : Fin m)→Fin (F i).order} {Y₀ Y₁ : List (Fin v)}
variable (P : HighPivotPlacement F D pivot roots Y₀ Y₁)

variable (F D pivot) in
noncomputable def seedLive (i : Fin m) : List (Fin (F i).order) := by
  classical
  exact (List.finRange _).filter (fun x => decide
    (pivot i=some x ∨ (⟨i,x⟩ : Site F)∈highSites F D (keepNonpivot F pivot)))

theorem mem_seed_live (i : Fin m) (x : Fin (F i).order) :
    x∈seedLive F D pivot i ↔ pivot i=some x ∨ (⟨i,x⟩ : Site F)∈highSites F D (keepNonpivot F pivot) := by
  classical
  simp [seedLive]

theorem seed_live_nodup (i : Fin m) : (seedLive F D pivot i).Nodup :=
  (List.nodup_finRange _).filter _

noncomputable def seedImage (fallback : Fin v) (i : Fin m) (x : Fin (F i).order) : Fin v := by
  classical
  exact if pivot i=some x then P.bin i
    else if h : (⟨i,x⟩ : Site F)∈highSites F D (keepNonpivot F pivot) then P.donor.image ⟨⟨i,x⟩,h⟩
    else fallback

theorem seed_at_pivot (fallback : Fin v) {i : Fin m} {x : Fin (F i).order}
    (h : pivot i=some x) : P.seedImage fallback i x=P.bin i := by
  classical
  simp [seedImage,h]

theorem seed_at_high (fallback : Fin v) {i : Fin m} {x : Fin (F i).order}
    (h : (⟨i,x⟩ : Site F)∈highSites F D (keepNonpivot F pivot)) :
    P.seedImage fallback i x=P.donor.image ⟨⟨i,x⟩,h⟩ := by
  classical
  have no := (mem_highSites F D _ _).mp h |>.2
  have notPivot : pivot i≠some x := by
    intro eq
    exact (of_decide_eq_true no) eq.symm
  simp only [seedImage,ite_eq_right notPivot,dite_eq_left h]

theorem seed_injective (fallback : Fin v) {i : Fin m} {x y : Fin (F i).order}
    (xm : x∈seedLive F D pivot i) (ym : y∈seedLive F D pivot i)
    (eq : P.seedImage fallback i x=P.seedImage fallback i y) : x=y := by
  rcases (mem_seed_live i x).mp xm with xP|xH <;>
    rcases (mem_seed_live i y).mp ym with yP|yH
  · exact Option.some.inj (xP.symm.trans yP)
  · rw [P.seed_at_pivot fallback xP,P.seed_at_high fallback yH] at eq
    exact False.elim (P.separate i x xP (eq.symm ▸ P.donor.in_union ⟨⟨i,y⟩,yH⟩))
  · rw [P.seed_at_high fallback xH,P.seed_at_pivot fallback yP] at eq
    exact False.elim (P.separate i y yP (eq ▸ P.donor.in_union ⟨⟨i,x⟩,xH⟩))
  · rw [P.seed_at_high fallback xH,P.seed_at_high fallback yH] at eq
    have h := congrArg Subtype.val (P.donor.injective eq)
    exact eq_of_heq (Sigma.mk.inj h).2

theorem seed_source_name (fallback : Fin v) (i : Fin m)
    (e : Edge (F i).order) (mem : e∈(F i).graph.edges)
    (low : e.low∈seedLive F D pivot i) (high : e.high∈seedLive F D pivot i) :
    let arc := Orientation.name (P.seedImage fallback i e.low,P.seedImage fallback i e.high)
    (∃ z : HighOriginalEdge F D (keepNonpivot F pivot), z.origin=⟨i,e⟩ ∧ (P.donor.payEdge z).val=arc) ∨
    (∃ z : PivotSpoke F D pivot,z.origin=⟨i,e⟩ ∧ (P.paySpoke z).val=arc) := by
  dsimp only
  have origin : (⟨i,e⟩ : Leaf.Occurrence F)∈Leaf.occurrences F := Leaf.occurs_iff.mpr mem
  rcases (mem_seed_live i e.low).mp low with lo|lo <;>
    rcases (mem_seed_live i e.high).mp high with hi|hi
  · exact False.elim (e.low_ne_high (Option.some.inj (lo.symm.trans hi)))
  · let z : PivotSpoke F D pivot :=
      ⟨⟨i,e⟩,origin,e.low,lo,.inl rfl,by simpa [other] using hi⟩
    refine Or.inr ⟨z,rfl,?_⟩
    rw [P.seed_at_pivot fallback lo,P.seed_at_high fallback hi,paySpoke,Leaf.name_ofDistinct]
    have eq : z.tip=(⟨⟨i,e.high⟩,hi⟩ : {u // u∈highSites F D (keepNonpivot F pivot)}) := by
      apply Subtype.ext
      simp [PivotSpoke.tip,z,other]
    rw [show P.donor.image z.tip=P.donor.image ⟨⟨i,e.high⟩,hi⟩ from congrArg P.donor.image eq]
  · let z : PivotSpoke F D pivot :=
      ⟨⟨i,e⟩,origin,e.high,hi,.inr rfl,by simpa [other,e.low_ne_high.symm] using lo⟩
    refine Or.inr ⟨z,rfl,?_⟩
    rw [P.seed_at_pivot fallback hi,P.seed_at_high fallback lo,paySpoke,Leaf.name_ofDistinct]
    have eq : z.tip=(⟨⟨i,e.low⟩,lo⟩ : {u // u∈highSites F D (keepNonpivot F pivot)}) := by
      apply Subtype.ext
      simp [PivotSpoke.tip,z,other,e.low_ne_high.symm]
    rw [show P.donor.image z.tip=P.donor.image ⟨⟨i,e.low⟩,lo⟩ from congrArg P.donor.image eq]
    exact Orientation.name_swap (P.donor.image ⟨⟨i,e.low⟩,lo⟩,P.bin i)
  · let z : HighOriginalEdge F D (keepNonpivot F pivot) := ⟨⟨i,e⟩,origin,lo,hi⟩
    exact Or.inl ⟨z,rfl,by
      rw [P.seed_at_high fallback lo,P.seed_at_high fallback hi,HighPlacement.payEdge,Leaf.name_ofDistinct]
      rfl⟩

private theorem name_ordered (e : Edge v) : Orientation.name (e.low,e.high)=e.val := by
  have le : e.low.val≤e.high.val := Nat.le_of_lt e.property
  simp only [Orientation.name,ite_eq_left le]
  rfl

noncomputable def seedEmbedding (H : Graph v) (fallback : Fin v) (i : Fin m)
    (highFree : ∀ x∈Y₀,∀ y∈Y₁,H.Adj x y)
    (pivotFree : ∀ i x,pivot i=some x→∀ y∈Y₀++Y₁,H.Adj (P.bin i) y) :
    PartialEmbedding (F i).graph H (seedLive F D pivot i) where
  image := P.seedImage fallback i
  injectiveOn := P.seed_injective fallback
  adjacent := by
    rintro x y xm ym ⟨e,em,ends⟩
    have adjOrdered (lo : e.low∈seedLive F D pivot i) (hi : e.high∈seedLive F D pivot i) :
        H.Adj (P.seedImage fallback i e.low) (P.seedImage fallback i e.high) := by
      rcases P.seed_source_name fallback i e em lo hi with ⟨z,_,eq⟩|⟨z,_,eq⟩
      · exact ⟨P.donor.payEdge z,P.donor.high_edge_available H highFree z,
          Leaf.sorted_name_inj (eq.symm.trans (name_ordered (P.donor.payEdge z)).symm)⟩
      · exact ⟨P.paySpoke z,P.spoke_available H z (pivotFree z.origin.1 z.root z.fixed),
          Leaf.sorted_name_inj (eq.symm.trans (name_ordered (P.paySpoke z)).symm)⟩
    rcases ends with ⟨l,h⟩|⟨l,h⟩
    · exact l ▸ h ▸ adjOrdered (l.symm ▸ xm) (h.symm ▸ ym)
    · exact l ▸ h ▸ H.adj_symm (adjOrdered (h.symm ▸ ym) (l.symm ▸ xm))

end BHPT.SmallCore.HighPivotPlacement
