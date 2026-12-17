module
public import BHPT.PinMergeMoments
public import BHPT.PinColorStock

@[expose] public section

namespace BHPT.AtomPrep.PinColor

open Coins Nibble
variable {l r k : Nat}

def copiesAt (k : Nat) (w : Rat) : Nat := (((k:Rat)*w).floor).toNat

theorem copy_floor_lower {k : Nat} {w : Rat} (nonneg : 0≤w) :
    (copiesAt k w:Rat)≤(k:Rat)*w := by
  have a : 0≤(k:Rat)*w := Rat.mul_nonneg Rat.natCast_nonneg nonneg
  have b : 0≤((k:Rat)*w).floor := (Rat.le_floor_iff).mpr (by simpa only [Rat.intCast_zero] using a)
  have e : ((copiesAt k w:Nat):Int)=((k:Rat)*w).floor := Int.toNat_of_nonneg b
  exact (show ((copiesAt k w:Nat):Rat)=(↑(((k:Rat)*w).floor):Rat) by
    rw [←e,Rat.intCast_natCast]) ▸ Rat.floor_le ((k:Rat)*w)

theorem copy_floor_upper {k : Nat} {w : Rat} (nonneg : 0≤w) :
    (k:Rat)*w<(copiesAt k w:Rat)+1 := by
  have a : 0≤(k:Rat)*w := Rat.mul_nonneg Rat.natCast_nonneg nonneg
  have b : 0≤((k:Rat)*w).floor := (Rat.le_floor_iff).mpr (by simpa only [Rat.intCast_zero] using a)
  have e : ((copiesAt k w:Nat):Int)=((k:Rat)*w).floor := Int.toNat_of_nonneg b
  have h := Rat.lt_floor_add_one ((k:Rat)*w)
  rw [←e,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_one] at h
  exact h

def repeated (k : Nat) (E : List (Line l r)) (w : Line l r→Rat) : List (Line l r) :=
  E.flatMap (fun e => List.replicate (copiesAt k (w e)) e)

theorem repeated_degree (k : Nat) (E : List (Line l r)) (w : Line l r→Rat) (p : Port l r) :
    degree (repeated k E w) p=
      (E.map (fun e => if touch p e then copiesAt k (w e) else 0)).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [degree,repeated,List.flatMap_cons,List.filter_append,List.length_append,
      List.filter_replicate,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : touch p e <;> simp [h,ih]

theorem cast_sum_nat (A : List Nat) : (A.sum:Rat)=(A.map (fun (x : Nat) => (x:Rat))).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.sum_cons,Rat.natCast_add,ih,List.map_cons]

theorem rounded_capacity (k : Nat) (E : List (Line l r)) (w : Line l r→Rat)
    (positive : ∀ e∈E,0≤w e)
    (cap : ∀ p,(E.map (fun e => if touch p e then w e else 0)).sum≤1) (p : Port l r) :
    degree (repeated k E w) p≤k := by
  apply Rat.natCast_le_natCast.mp
  rw [repeated_degree,cast_sum_nat,List.map_map]
  calc
    _ ≤ (E.map (fun e => (k:Rat)*(if touch p e then w e else 0))).sum := by
      apply rat_sum_map_le
      intro e eh
      change ((if touch p e then copiesAt k (w e) else 0 : Nat):Rat)≤_
      by_cases h : touch p e
      · simp only [ite_eq_left h]
        exact copy_floor_lower (positive e eh)
      · rw [ite_eq_right h,ite_eq_right h]
        change (0:Rat)≤(k:Rat)*0
        rw [Rat.mul_zero]
        exact Rat.le_refl
    _ ≤ (k:Rat) := by
      rw [rat_sum_map_scale]
      simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (cap p) (Rat.natCast_nonneg (a := k))

def restricted (base : Line l r→Rat) (scale : Rat) (keep : Port l r→Bool) (e : Line l r) : Rat :=
  if keep (left e) && keep (right e) then scale*base e else 0

theorem rounded_pin_colors (k : Nat) (E : List (Line l r)) (base : Line l r→Rat)
    (D scale : Rat) (keep : Port l r→Bool) (s0 : 0≤scale) (s1 : scale*D≤1)
    (positive : ∀ e∈E,0≤base e)
    (cap : ∀ p,(E.map (fun e => if touch p e then base e else 0)).sum≤D) :
    ∃ Color : Fin k→List (Line l r),
      (∀ c,(Color c).Pairwise (fun e f => ∀ p,touch p e→¬touch p f)) ∧
      (∀ v : Line l r→Nat,
         ((List.finRange k).map (fun c => ((Color c).map v).sum)).sum=
           ((repeated k E (restricted base scale keep)).map v).sum) := by
  apply dyadic_color_all
  apply rounded_capacity
  · intro e eh
    unfold restricted
    split
    · exact Rat.mul_nonneg s0 (positive e eh)
    · exact Rat.le_refl
  · intro p
    have s : (E.map (fun e => if touch p e then restricted base scale keep e else 0)).sum≤
      (E.map (fun e => scale*(if touch p e then base e else 0))).sum := by
      apply rat_sum_map_le
      intro e eh
      by_cases h : touch p e
      · simp only [ite_eq_left h,restricted]
        split
        · exact Rat.le_refl
        · exact Rat.mul_nonneg s0 (positive e eh)
      · simp only [ite_eq_right h,Rat.mul_zero]
        exact Rat.le_refl
    rw [rat_sum_map_scale] at s
    exact Rat.le_trans s (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (cap p) s0) s1)

end BHPT.AtomPrep.PinColor
