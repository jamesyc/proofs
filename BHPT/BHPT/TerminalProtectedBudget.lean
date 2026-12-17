module
public import BHPT.TerminalProtectedRows

@[expose] public section

namespace BHPT.Coins

variable {α β : Type} [DecidableEq α]

/-- One physical coin enters at most one contribution of a fixed
protected-stock row. Different rows may reuse the same coins. -/
theorem coordinate_row_width (k : β→List α) (Z : List β)
    (sep : Z.Pairwise (fun x y => ∀ a∈k x,a∉k y)) (a : α) :
    addressWidth (Z.map (fun z => coordinateProduct (k z))) a≤1 := by
  induction Z with
  | nil => change (0:Rat)≤1; decide
  | cons z Z ih =>
    have h := List.pairwise_cons.mp sep
    unfold addressWidth
    simp only [List.map_cons,List.sum_cons,coordinate_product_addresses,coordinate_product_width]
    by_cases atZ : a∈k z
    · have here : ∀ x∈Z,a∉k x := fun x hx => h.1 x hx a atZ
      have zero : (Z.map (fun x => if a∈k x then (1:Rat) else 0)).sum=0 := by
        rw [show (Z.map (fun x => if a∈k x then (1:Rat) else 0)) = Z.map (fun _ => (0:Rat)) from
          List.map_congr_left (fun x hx => ite_eq_right (here x hx))]
        rw [rat_sum_const,Rat.mul_zero]
      simp only [ite_eq_left atZ,List.map_map,Function.comp_def,coordinate_product_addresses,
        coordinate_product_width,zero,Rat.add_zero]
      exact Rat.le_refl
    · rw [ite_eq_right atZ,Rat.zero_add]
      exact ih h.2

theorem coordinate_row_total (L : List α) (nd : L.Nodup) (k : β→List α) (Z : List β) (B : Nat)
    (cap : ∀ z∈Z,(k z).length≤B) :
    rangeTotal L (Z.map (fun z => coordinateProduct (k z)))≤(Z.length:Rat)*B := by
  unfold rangeTotal
  rw [List.map_map]
  simp only [Function.comp_def,coordinate_product_addresses,coordinate_product_width,Rat.mul_one]
  have le := rat_sum_map_le Z (fun z => ((L.filter (fun a => decide (a∈k z))).length:Rat))
      (fun _ => (B:Rat)) (fun z hz => by
    apply Rat.natCast_le_natCast.mpr
    apply Nat.le_trans _ (cap z hz)
    apply List.Nodup.length_le_of_subset (nd.filter (fun a => decide (a∈k z)))
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [rat_sum_const] at le
  exact le

end BHPT.Coins

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

theorem protected_path_width (y x : Fin v) (Z : List (CleanPathTip y x)) (nd : Z.Nodup)
    (a : Address v g) :
    addressWidth (protectedPathTerms y x Z) a≤1 := by
  apply coordinate_row_width
  exact nd.imp (fun firstSecond a ha hb => path_coords_separate y x firstSecond ha hb)

theorem protected_mask_width (y : Fin v) (i j : Fin g) (Z : List (CleanMaskTip y)) (nd : Z.Nodup)
    (a : Address v g) :
    addressWidth (protectedMaskTerms y i j Z) a≤1 := by
  apply coordinate_row_width
  exact nd.imp (fun firstSecond a ha hb => mask_coords_separate y i j firstSecond ha hb)

theorem protected_path_total (L : List (Address v g)) (nd : L.Nodup)
    (y x : Fin v) (Z : List (CleanPathTip y x)) :
    rangeTotal L (protectedPathTerms y x Z)≤(Z.length:Rat)*2 :=
  coordinate_row_total L nd _ Z 2 (fun _ _ => by simp [pathCoordinates])

theorem protected_mask_total (L : List (Address v g)) (nd : L.Nodup)
    (y : Fin v) (i j : Fin g) (Z : List (CleanMaskTip y)) :
    rangeTotal L (protectedMaskTerms y i j Z)≤(Z.length:Rat)*3 := by
  apply coordinate_row_total L nd _ Z 3
  intro z _
  by_cases ij : i=j <;> simp [maskCoordinates,ij]

end BHPT.TerminalMoments
