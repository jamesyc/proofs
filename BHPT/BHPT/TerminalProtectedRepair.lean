module
public import BHPT.TerminalProtectedSample

@[expose] public section

namespace BHPT.Coins

open Nibble
variable {α β : Type} [DecidableEq α]

theorem coordinate_score_count (k : β→List α) (Z : List β) (ω : α→Bool) :
    scoreOf (Z.map fun z => coordinateProduct (k z)) ω=((Z.filter fun z => (k z).all ω).length:Rat) := by
  unfold scoreOf
  rw [List.map_map]
  simp only [Function.comp_def,coordinate_product_eval,indicator]
  rw [← sum_filter_as_ite,rat_sum_const,Rat.mul_one]

/-- Pointwise accounting for a repair: an omitted physical label
destroys at most one contribution to a fixed protected row. -/
theorem coordinate_score_survives [BEq β] [LawfulBEq β] (k : β→List α) (Z D : List β) (nd : Z.Nodup)
    (ω : α→Bool) :
    scoreOf (Z.map fun z => coordinateProduct (k z)) ω≤ (D.length:Rat) +
      ((Z.filter (fun z => (k z).all ω && decide (z∉D))).length:Rat) := by
  let S := Z.filter (fun z => (k z).all ω)
  let f : β→Bool := fun z => decide (z∉D)
  have h := (List.filter_append_perm f S).length_eq
  rw [List.length_append] at h
  have a : (S.filter fun z => !f z).length≤D.length := by
    apply List.Nodup.length_le_of_subset ((nd.filter _).filter _)
    intro z hz
    have t := (List.mem_filter.mp hz).2
    simpa [f] using t
  rw [coordinate_score_count]
  have eq : S.filter f=Z.filter (fun z => (k z).all ω && decide (z∉D)) := by
    rw [List.filter_filter]
    simp only [f,Bool.and_comm]
  rw [←eq,←Rat.natCast_add]
  apply Rat.natCast_le_natCast.mpr
  change S.length≤D.length+(S.filter f).length
  omega

end BHPT.Coins

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

theorem physical_address_adj (R : Graph v) (y z : Fin v) (ne : y≠z)
    (h : Edge.ofDistinct y z ne∈R.edges) : R.Adj y z := by
  unfold Edge.ofDistinct at h
  split at h
  · exact ⟨_,h,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,h,.inr ⟨rfl,rfl⟩⟩

/-- A protected two-path is still a genuine two-path after bulk
repair unless one of the explicitly discarded tips paid for it. -/
theorem protected_path_after_repair (ω : Address v g→Bool) (R : Graph v) (y x : Fin v)
    (Z D : List (CleanPathTip y x)) (nd : Z.Nodup)
    (keep : ∀ z∈Z,z∉D→
      ∀ e : Edge v,(Sum.inl e : Address v g)∈pathCoordinates y x z→ω (.inl e)=true→e∈R.edges) :
    scoreOf (protectedPathTerms y x Z) ω≤(D.length:Rat)+((retainedNeighbors R y x).length:Rat) := by
  let S := Z.filter (fun z => (pathCoordinates y x z).all ω && decide (z∉D))
  have part : (S.map Subtype.val).Nodup :=
    nodup_key_of_injective_on _ _ (nd.filter _) (fun _ _ h => Subtype.ext h)
  have size := List.Nodup.length_le_of_subset (l₂ := retainedNeighbors R y x) part (by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have test := List.mem_filter.mp hu
    have e := Bool.and_eq_true_iff.mp test.2
    have d := of_decide_eq_true e.2
    have all := List.all_eq_true.mp e.1
    have h1 : (Sum.inl (Edge.ofDistinct y u.val u.property.1.symm) : Address v g)∈pathCoordinates y x u := by
      simp [pathCoordinates]
    have h2 : (Sum.inl (Edge.ofDistinct x u.val u.property.2.symm) : Address v g)∈pathCoordinates y x u := by
      simp [pathCoordinates]
    exact retained_neighbor_mem.mpr ⟨physical_address_adj _ _ _ _ (keep u test.1 d _ h1 (all _ h1)),
      physical_address_adj _ _ _ _ (keep u test.1 d _ h2 (all _ h2))⟩)
  rw [List.length_map] at size
  calc
    _ ≤ (D.length:Rat)+(S.length:Rat) := by
      simpa only [S,protectedPathTerms] using coordinate_score_survives (pathCoordinates y x) Z D nd ω
    _ ≤ _ := Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr size)

/-- The paired-slot stock after allowing the same omitted-label
accounting. If i=j its one permission is tested once and used twice. -/
theorem protected_mask_after_repair (ω : Address v g→Bool) (R : Graph v)
    (allow : Fin g×Fin v→Bool) (y : Fin v) (i j : Fin g)
    (Z D : List (CleanMaskTip y)) (nd : Z.Nodup)
    (keepEdge : ∀ z∈Z,z∉D→ω (.inl (Edge.ofDistinct y z.val z.property.symm))=true→
      (Edge.ofDistinct y z.val z.property.symm)∈R.edges)
    (keepSlot : ∀ z∈Z,z∉D→∀ a : Fin g,ω (.inr (a,z.val))=true→allow (a,z.val)=true) :
    scoreOf (protectedMaskTerms y i j Z) ω≤(D.length:Rat)+((commonTags R allow y i j).length:Rat) := by
  let S := Z.filter (fun z => (maskCoordinates y i j z).all ω && decide (z∉D))
  have part : (S.map Subtype.val).Nodup :=
    nodup_key_of_injective_on _ _ (nd.filter _) (fun _ _ h => Subtype.ext h)
  have size := List.Nodup.length_le_of_subset
    (l₂ := (commonTags R allow y i j).map (fun e => e.arc.2)) part (by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      have test := List.mem_filter.mp hu
      have e := Bool.and_eq_true_iff.mp test.2
      have d := of_decide_eq_true e.2
      have all := List.all_eq_true.mp e.1
      have h1 : (Sum.inl (Edge.ofDistinct y u.val u.property.symm) : Address v g)∈maskCoordinates y i j u := by
        simp [maskCoordinates]
      have h2 : (Sum.inr (i,u.val) : Address v g)∈maskCoordinates y i j u := by
        simp [maskCoordinates]
      have h3 : (Sum.inr (j,u.val) : Address v g)∈maskCoordinates y i j u := by
        by_cases ij : i=j <;> simp [maskCoordinates,ij]
      obtain ⟨tag,ht,eq⟩ := neighbor_tag_exact.mp
        (physical_address_adj R y u.val u.property.symm (keepEdge u test.1 d (all _ h1)))
      have ai := keepSlot u test.1 d i (all _ h2)
      have aj := keepSlot u test.1 d j (all _ h3)
      refine List.mem_map.mpr ⟨tag,List.mem_filter.mpr ⟨ht,?_⟩,eq⟩
      rw [eq,ai,aj]
      rfl)
  simp only [List.length_map] at size
  calc
    _ ≤ (D.length:Rat)+(S.length:Rat) := by
      simpa only [S,protectedMaskTerms] using coordinate_score_survives (maskCoordinates y i j) Z D nd ω
    _ ≤ _ := Rat.add_le_add_left.mpr (Rat.natCast_le_natCast.mpr size)

end BHPT.TerminalMoments
