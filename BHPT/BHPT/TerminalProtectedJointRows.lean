module
public import BHPT.TerminalProtectedRepair
public import BHPT.PathCaseRawThinNative

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble
variable {v g : Nat}

/-- Convert the actual two-hop and paired-mask observations to the
normalized raw rows used by the shared keep-and-thin sampler. -/
def RawStockLabel.coordinates : RawStockLabel v g→List (List (Address v g))
  | .masks y i j => (cleanMaskTips y).map (maskCoordinates y i j)
  | .paths y x => if y=x then [] else (cleanPathTips y x).map (pathCoordinates y x)

theorem RawStockLabel.coords_terms (t : RawStockLabel v g) :
    t.terms=t.coordinates.map coordinateProduct := by
  cases t with
  | masks y i j => simp only [RawStockLabel.terms,RawStockLabel.coordinates,protectedMaskTerms,List.map_map]; rfl
  | paths y x =>
    by_cases h : y=x <;> simp only [RawStockLabel.terms,RawStockLabel.coordinates,h,ite_true,ite_false,
      protectedPathTerms,List.map_map,List.map_nil,Function.comp_def]

theorem RawStockLabel.coord_count (t : RawStockLabel v g) : t.coordinates.length≤v := by
  cases t with
  | masks y i j => exact (by simpa only [RawStockLabel.coordinates,List.length_map] using (clean_mask_size y).2)
  | paths y x =>
    by_cases h : y=x
    · simp only [RawStockLabel.coordinates,h,ite_true,List.length_nil,Nat.zero_le]
    · simpa only [RawStockLabel.coordinates,h,ite_false,List.length_map] using (clean_path_size y x).2

theorem RawStockLabel.coord_quality (t : RawStockLabel v g) (L : List (Address v g)) (m : L∈t.coordinates) :
    L.Nodup ∧ L.length≤3 := by
  cases t with
  | masks y i j =>
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    refine ⟨mask_coords_nd _ _ _ _,?_⟩
    by_cases h : i=j <;> simp [maskCoordinates,h]
  | paths y x =>
    by_cases h : y=x
    · simp [RawStockLabel.coordinates,h] at m
    · rw [RawStockLabel.coordinates,ite_eq_right h] at m
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
      exact ⟨path_coords_nd _ _ h _,by change 2≤3; decide⟩

private def weightedCoordinate (q : Rat) (q0 : 0≤q) (L : List (Address v g)) : TestTerm (Address v g) :=
  ⟨L.map (fun a => (a,true)),q,q0⟩

private theorem host_inv_nonnegative (v : Nat) : 0≤(v:Rat)⁻¹ := by
  by_cases h : v=0
  · subst v
    decide +kernel
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h)))

def RawStockLabel.normalizedRows (t : RawStockLabel v g) : List (TestTerm (Address v g)) :=
  t.coordinates.map (weightedCoordinate (v:Rat)⁻¹ (host_inv_nonnegative v))

private theorem weighted_coords (q : Rat) (q0 : 0≤q) (L : List (Address v g)) :
    (weightedCoordinate q q0 L).bits.map Prod.fst=L := by
  simp [weightedCoordinate,List.map_map,Function.comp_def]

theorem RawStockLabel.normalized_quality (t : RawStockLabel v g) (u : TestTerm (Address v g))
    (m : u∈t.normalizedRows) : (u.bits.map Prod.fst).Nodup ∧ u.bits.length≤3 := by
  obtain ⟨L,hm,rfl⟩ := List.mem_map.mp m
  have h := t.coord_quality L hm
  exact ⟨by rw [weighted_coords]; exact h.1,by simpa only [weightedCoordinate,List.length_map] using h.2⟩

theorem RawStockLabel.normalized_sum (t : RawStockLabel v g) (v0 : 0<v) :
    (t.normalizedRows.map TestTerm.weight).sum≤1 := by
  unfold RawStockLabel.normalizedRows
  rw [List.map_map]
  change (t.coordinates.map (fun _ => (v:Rat)⁻¹)).sum≤1
  rw [rat_sum_const]
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr t.coord_count)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))] at b

theorem RawStockLabel.normalized_width (t : RawStockLabel v g) (a : Address v g) :
    sensitivity t.normalizedRows a=(v:Rat)⁻¹*addressWidth t.terms a := by
  unfold sensitivity RawStockLabel.normalizedRows addressWidth
  rw [t.coords_terms,List.map_map,List.map_map,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro L _
  simp only [Function.comp_def,TestTerm.sensitivity,weighted_coords,coordinate_product_addresses,coordinate_product_width]
  by_cases h : a∈L
  · simp only [h,ite_true,weightedCoordinate,Rat.mul_one]
  · simp only [h,ite_false,Rat.mul_zero]

theorem RawStockLabel.normalized_score (t : RawStockLabel v g) (ω : Address v g→Bool) :
    score t.normalizedRows ω=(v:Rat)⁻¹*scoreOf t.terms ω := by
  unfold score RawStockLabel.normalizedRows scoreOf
  rw [t.coords_terms,List.map_map,List.map_map,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro L _
  simp only [Function.comp_def,TestTerm.score,weightedCoordinate,coordinate_product_eval,
    takes,List.all_map,validBit,Bool.true_beq]

end BHPT.TerminalMoments
