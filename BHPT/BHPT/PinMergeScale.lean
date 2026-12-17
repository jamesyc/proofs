module
public import BHPT.PinMergeMoments

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

theorem unit_pow_bernoulli (ε : Rat) (ε0 : 0≤ε) (ε1 : ε≤1) (j : Nat) :
    1-(j:Rat)*ε≤(1-ε)^j := by
  induction j with
  | zero => simp only [Rat.pow_zero]; grind
  | succ j ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih (by grind : 0≤1-ε)
    have q := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) ε0) ε0
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem geometric_decay_product (β : Rat) (β0 : 0≤β) (β1 : β≤1) (j : Nat) :
    (1-β)^j*(1+(j:Rat)*β)≤1 := by
  induction j with
  | zero => simp only [Rat.pow_zero]; grind
  | succ j ih =>
    have q := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0≤(j:Rat)+1) β0) β0
    have a : (1-β)*(1+((j:Rat)+1)*β)≤1+(j:Rat)*β := by grind
    have b := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (by grind : 0≤1-β) (n := j))
    rw [←Rat.mul_assoc] at b
    rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]
    exact Rat.le_trans b ih

theorem merge_budget (L d : Nat) (β ε : Rat) (β0 : 0<β) (β1 : β≤1) (ε0 : 0≤ε)
    (ε1 : ε≤1) (perStep : 2*β≤ε) (run : 2≤β*(1+((d+1:Nat):Rat)*β))
    (total : (L:Rat)*ε≤1) :
    ((1:Rat)/2)^L*(1-(L:Rat)*ε)≤(((1:Rat)/2)*((1-β)-2*(1-β)^(d+1)))^L := by
  have s := geometric_decay_product β (Rat.le_of_lt β0) β1 (d+1)
  have nz : 0<1+((d+1:Nat):Rat)*β := by
    have p := Rat.mul_nonneg (Rat.natCast_nonneg (a := d+1)) (Rat.le_of_lt β0)
    grind
  have tail : 2*(1-β)^(d+1)≤β := by
    apply Rat.le_of_mul_le_mul_right _ nz
    rw [Rat.mul_assoc]
    have lhs := Rat.mul_le_mul_of_nonneg_left s (by decide : (0:Rat)≤2)
    rw [Rat.mul_one] at lhs
    exact Rat.le_trans lhs run
  let p := (1-β)-2*(1-β)^(d+1)
  have p0 : 0≤p := by
    change 0≤(1-β)-2*(1-β)^(d+1)
    grind
  have lo : 1-ε≤p := by
    change 1-ε≤(1-β)-2*(1-β)^(d+1)
    grind
  have m : (1-ε)^L≤p^L := by
    induction L with
    | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
    | succ L ih =>
      have h := ih (by
        have a := Rat.mul_le_mul_of_nonneg_right (show (L:Rat)≤((L+1:Nat):Rat) from
          Rat.natCast_le_natCast.mpr (by omega)) ε0
        exact Rat.le_trans a total)
      rw [Rat.pow_succ,Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (by grind : 0≤1-ε))
        (Rat.mul_le_mul_of_nonneg_left lo (Rat.pow_nonneg p0))
  have z := Rat.le_trans (unit_pow_bernoulli ε ε0 ε1 L) m
  have h0 : 0≤(1:Rat)/2 := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  change _≤(((1:Rat)/2)*p)^L
  have mulpow (a b : Rat) (n : Nat) : (a*b)^n=a^n*b^n := by
    induction n with
    | zero => simp only [Rat.pow_zero,Rat.mul_one]
    | succ n ih => rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,ih]; grind
  rw [mulpow]
  exact Rat.mul_le_mul_of_nonneg_left z (Rat.pow_nonneg h0)

end BHPT.AtomPrep.PinMerge
