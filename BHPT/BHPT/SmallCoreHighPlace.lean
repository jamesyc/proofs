module
public import BHPT.SmallCoreHigh

@[expose] public section

/-! Actual placement of original high vertices into two disjoint donor
palettes. Every high-high edge is then a fresh physical edge if the
cross palette is free. All edge IDs remain associated with their guests. -/
namespace BHPT.SmallCore

variable {m v : Nat} {F : Family m} {D : Nat}
variable {keep : (i : Fin m) → Fin (F i).order → Bool}
variable {roots : (i : Fin m) → Fin (F i).order} {Y₀ Y₁ : List (Fin v)}

noncomputable def paletteOf (roots : (i : Fin m) → Fin (F i).order)
    (s : Site F) : Bool := side (F s.1) (roots s.1) s.2

structure HighPlacement (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool)
    (roots : (i : Fin m) → Fin (F i).order) (Y₀ Y₁ : List (Fin v)) where
  image : {s // s∈highSites F D keep} → Fin v
  injective : ∀ {x y}, image x=image y → x=y
  donorSide : ∀ s, image s∈(if paletteOf roots s.val then Y₁ else Y₀)

theorem place_high_vertices (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool)
    (roots : (i : Fin m) → Fin (F i).order) (Y₀ Y₁ : List (Fin v))
    (nd₀ : Y₀.Nodup) (nd₁ : Y₁.Nodup) (apart : ∀ y∈Y₀,y∉Y₁)
    (room : 2*totalEdges F≤(D+1)*min Y₀.length Y₁.length) :
    Nonempty (HighPlacement F D keep roots Y₀ Y₁) := by
  let H := highSites F D keep
  let pal (b : Bool) := if b then Y₁ else Y₀
  have budget : H.length≤min Y₀.length Y₁.length :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (highSites_mass F D keep) room) (by omega)
  have fits (b : Bool) : (bucket H (paletteOf roots) b).length≤(pal b).length := by
    have h : (bucket H (paletteOf roots) b).length≤H.length := List.filter_sublist.length_le
    cases b
    · exact Nat.le_trans h (Nat.le_trans budget (Nat.min_le_left ..))
    · exact Nat.le_trans h (Nat.le_trans budget (Nat.min_le_right ..))
  have unique (b : Bool) : (pal b).Nodup := by
    cases b
    · exact nd₀
    · exact nd₁
  have disjoint {a b : Bool} {y : Fin v} (ha : y∈pal a) (hb : y∈pal b) : a=b := by
    cases a <;> cases b
    · rfl
    · exact False.elim (apart y ha hb)
    · exact False.elim (apart y hb ha)
    · rfl
  obtain ⟨f,pay,inj⟩ := assign_by_buckets H (paletteOf roots) pal unique disjoint fits
  exact ⟨⟨f,inj,pay⟩⟩

structure HighOriginalEdge (F : Family m) (D : Nat)
    (keep : (i : Fin m) → Fin (F i).order → Bool) where
  origin : Leaf.Occurrence F
  present : origin∈Leaf.occurrences F
  lowHigh : (⟨origin.1,origin.2.low⟩ : Site F)∈highSites F D keep
  highHigh : (⟨origin.1,origin.2.high⟩ : Site F)∈highSites F D keep

namespace HighOriginalEdge

def low (e : HighOriginalEdge F D keep) : {s // s∈highSites F D keep} :=
  ⟨⟨e.origin.1,e.origin.2.low⟩,e.lowHigh⟩

def high (e : HighOriginalEdge F D keep) : {s // s∈highSites F D keep} :=
  ⟨⟨e.origin.1,e.origin.2.high⟩,e.highHigh⟩

theorem different (e : HighOriginalEdge F D keep) : e.low≠e.high := by
  intro eq
  have h : (Sigma.mk e.origin.1 e.origin.2.low : Site F) =
      Sigma.mk e.origin.1 e.origin.2.high := congrArg Subtype.val eq
  exact e.origin.2.low_ne_high (eq_of_heq (Sigma.mk.inj h).2)

theorem twoSides (e : HighOriginalEdge F D keep) :
    paletteOf roots e.low.val ≠ paletteOf roots e.high.val :=
  original_edge_opposite_sides (F e.origin.1) (roots e.origin.1) e.origin.2
    (Leaf.occurs_iff.mp e.present)

end HighOriginalEdge

namespace HighPlacement

variable (M : HighPlacement F D keep roots Y₀ Y₁)

def payEdge (e : HighOriginalEdge F D keep) : Edge v :=
  Edge.ofDistinct (M.image e.low) (M.image e.high)
    (fun eq => e.different (M.injective eq))

/-- Cross-donor freshness is the only host-side assumption. -/
theorem high_edge_available (G : Graph v)
    (available : ∀ x∈Y₀, ∀ y∈Y₁, G.Adj x y)
    (e : HighOriginalEdge F D keep) : M.payEdge e∈G.edges := by
  have low := M.donorSide e.low
  have high := M.donorSide e.high
  have different := e.twoSides (roots := roots)
  have adj : G.Adj (M.image e.low) (M.image e.high) := by
    cases hl : paletteOf roots e.low.val <;> cases hh : paletteOf roots e.high.val
    · exact False.elim (different (hl.trans hh.symm))
    · exact available _ (by simpa [hl] using low) _ (by simpa [hh] using high)
    · exact G.adj_symm (available _ (by simpa [hh] using high) _ (by simpa [hl] using low))
    · exact False.elim (different (hl.trans hh.symm))
  exact Graph.mem_edge_of_adj _ adj

/-- No two original high-high edges can claim the same physical
unordered host edge, even across different unrestricted guests. -/
theorem high_edge_injective (a b : HighOriginalEdge F D keep)
    (eq : M.payEdge a=M.payEdge b) : a.origin=b.origin := by
  have p : Orientation.name (M.image a.low,M.image a.high) =
      Orientation.name (M.image b.low,M.image b.high) := by
    have eq' := congrArg Subtype.val eq
    unfold payEdge at eq'
    rwa [Leaf.name_ofDistinct,Leaf.name_ofDistinct] at eq'
  rcases Leaf.sorted_name_inj p with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · have aLow := congrArg Subtype.val (M.injective e₁)
    have aHigh := congrArg Subtype.val (M.injective e₂)
    obtain ⟨⟨i,e⟩,ha,al,ah⟩ := a
    obtain ⟨⟨j,f⟩,hb,bl,bh⟩ := b
    have ij : i=j := congrArg Sigma.fst aLow
    subst j
    have el : e.low=f.low := eq_of_heq (Sigma.mk.inj aLow).2
    have eh : e.high=f.high := eq_of_heq (Sigma.mk.inj aHigh).2
    have same : e=f := Subtype.ext (Prod.ext el eh)
    exact congrArg (fun e => (Sigma.mk i e : Leaf.Occurrence F)) same
  · have aLow := congrArg Subtype.val (M.injective e₁)
    have aHigh := congrArg Subtype.val (M.injective e₂)
    obtain ⟨⟨i,e⟩,ha,al,ah⟩ := a
    obtain ⟨⟨j,f⟩,hb,bl,bh⟩ := b
    have ij : i=j := congrArg Sigma.fst aLow
    subst j
    have el : e.low=f.high := eq_of_heq (Sigma.mk.inj aLow).2
    have eh : e.high=f.low := eq_of_heq (Sigma.mk.inj aHigh).2
    have ep := e.property
    have fp := f.property
    change e.low.val<e.high.val at ep
    change f.low.val<f.high.val at fp
    rw [el,eh] at ep
    omega

end HighPlacement
end BHPT.SmallCore
