module
public import BHPT.AtomAnchorCalibratedRows

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def NativeAnchorPaint.queryMenu (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (M : Rat) (M0 : 0≤M) (room : ∀ i D y,Box (P.queryCoeff (b i D) i D y) M) :
    List (AtomTupleForecast v g c) :=
  (List.finRange g).flatMap (fun i => (shortHistories v 3).map
    (fun D => P.queryForecast z (W i D) (b i D) i D M M0 (room i D)))

theorem NativeAnchorPaint.query_mem (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (M : Rat) (M0 : 0≤M) (room : ∀ i D y,Box (P.queryCoeff (b i D) i D y) M)
    (i : Fin g) (D : List (Fin v)) (d3 : D.length≤3) :
    P.queryForecast z (W i D) (b i D) i D M M0 (room i D)∈P.queryMenu z W b M M0 room :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨D,short_history_mem D d3,rfl⟩⟩

theorem three_history_count (v : Nat) :
    (shortHistories v 3).length=1+v+v^2+v^3 := by
  rw [shortHistories,List.length_flatMap,show List.range (3+1)=[0,1,2,3] by decide]
  simp only [label_tuple_count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.pow_zero,Nat.pow_one,Nat.add_zero]
  omega

/-- Every denominator and every augmented predecessor row can be
fixed before the tape is drawn. A positive realization chooses
a record from this bounded family; it does not choose a new test
after seeing the outcome. -/
theorem NativeAnchorPaint.query_menu_count (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (M : Rat) (M0 : 0≤M) (room : ∀ i D y,Box (P.queryCoeff (b i D) i D y) M)
    (large : 2≤v) (guests : g≤2*v) :
    (P.queryMenu z W b M M0 room).length≤v^7 := by
  rw [NativeAnchorPaint.queryMenu,List.length_flatMap]
  simp only [List.length_map,DegreeLedger.sum_map_const,List.length_finRange,three_history_count]
  have p1 : 1≤v^3 := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have p2 : v≤v^3 := by simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (by omega : 0<v) (show 1≤3 by decide))
  have p3 : v^2≤v^3 := Nat.pow_le_pow_right (by omega : 0<v) (show 2≤3 by decide)
  have a : 1+v+v^2+v^3≤4*v^3 := by omega
  have m := Nat.mul_le_mul a guests
  have r : (4*v^3)*(2*v)=8*v^4 := by
    rw [show v^4=v^3*v from rfl]
    calc
      _ = (4*2)*(v^3*v) := by ac_rfl
      _ = _ := rfl
  rw [r] at m
  have q := Nat.mul_le_mul_right (v^4) (show 8≤v^3 from Nat.pow_le_pow_left large 3)
  rw [←Nat.pow_add] at q
  exact Nat.le_trans m q

theorem NativeAnchorPaint.query_menu_arity (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (M : Rat) (M0 : 0≤M) (room : ∀ i D y,Box (P.queryCoeff (b i D) i D y) M)
    {J : AtomTupleForecast v g c} (member : J∈P.queryMenu z W b M M0 room) :
    J.free=1 ∧ J.tags.length≤4 := by
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp member
  obtain ⟨L,lm,rfl⟩ := List.mem_map.mp p
  obtain ⟨d,dm,m⟩ := List.mem_flatMap.mp lm
  have a := List.mem_range.mp dm
  have l := label_tuple_length m
  rw [P.query_size]
  exact ⟨rfl,by omega⟩

theorem norm_masked_anchor_mean (f : Fin v→Rat) (W : Fin v→Bool) (C : Rat) (v0 : 0<v)
    (laws : ∀ y,0≤f y ∧ f y≤C) (norm : anchorSum f=(v:Rat)) :
    Box (anchorSum (anchorNum f W)/(v:Rat)-1) ((anchorReject W:Rat)*C/(v:Rat)) := by
  let N := (v:Rat)
  have N0 : 0<N := Rat.natCast_pos.mpr v0
  have iv : 0≤N⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  have div := Rat.mul_inv_cancel N (Rat.ne_of_gt N0)
  have stock := anchor_numerator_split f W
  rw [norm] at stock
  have bad := anchor_reject_cost f W C laws
  have bad0 := Rat.mul_nonneg bad.1 iv
  have err := Rat.mul_le_mul_of_nonneg_right bad.2 iv
  have eq : anchorSum (anchorNum f W)/N-1=-(anchorSum (anchorNum f (fun z => !W z))*N⁻¹) := by
    have k := congrArg (fun r => r*N⁻¹) stock
    change N*N⁻¹=(anchorSum (anchorNum f W)+anchorSum (anchorNum f (fun z => !W z)))*N⁻¹ at k
    rw [div,Rat.add_mul] at k
    simp only [Rat.div_def]
    grind
  rw [eq]
  exact ⟨Rat.neg_le_neg err,by grind⟩

end BHPT.AtomPrep.PinMerge
