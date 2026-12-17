module
public import BHPT.SmallCoreMaskBasic

@[expose] public section

/-! Normalized VL §2 basic supply. Later placement may use any
terminal order: each group in the book is fixed on the original
weights before the sampled mask is drawn. -/
namespace BHPT.SmallCore.MaskCoins
open SafePairs MaskGram
variable {b q : Nat}

theorem BasicMasks.type_pair {W : WeightBook b} {σ e : Rat} {M : Fin b→Fin q→Bool}
    (B : BasicMasks W σ e M) (g : Fin 4)
    (mass : totalWeight W g≤(11:Rat)/10*(q:Rat)) (fee : e≤(9:Rat)/10*σ*σ*(q:Rat))
    (x y : Fin q) (ne : x≠y) :
    columnJoint W M g x y≤2*σ*σ*(q:Rat) := by
  have h := B.columnOverlap g x y ne
  have m := Rat.mul_le_mul_of_nonneg_left mass (MaskGram.square_nonneg σ)
  grind

theorem BasicMasks.terminal_supply {W : WeightBook b} {σ e ε : Rat} {M : Fin b→Fin q→Bool}
    (B : BasicMasks W σ e M) (g : Fin 4) (σ0 : 0≤σ)
    (mass : ε*(q:Rat)≤totalWeight W g) (fee : e≤(1:Rat)/2*σ*ε*(q:Rat))
    (x : Fin q) :
    (1:Rat)/2*σ*ε*(q:Rat)≤columnWeight W M g x := by
  have h := (B.columns g x).1
  have m := Rat.mul_le_mul_of_nonneg_left mass σ0
  grind

theorem BasicMasks.enough_rows {W : WeightBook b} {σ e : Rat} {M : Fin b→Fin q→Bool}
    (B : BasicMasks W σ e M) (fee : e≤(1:Rat)/100*σ*(q:Rat)) (i : Fin b) :
    (99:Rat)/100*σ*(q:Rat)≤rowCount M i := by
  have h := (B.rows i).1
  grind

/-- Exact threshold on the original order for a cell of size at
least b/22 and block size b = 2 * floor(n/(2Q)). Q is the number-
of-blocks scale, not the mask columns. -/
def originalMaskOrder (d Q : Nat) : Nat := 44*Q*(maskCutoff d+1)

theorem pool_cutoff_from_order (d Q n q : Nat) (Q0 : 0<Q)
    (order : originalMaskOrder d Q≤n) (cells : 2*(n/(2*Q))≤22*q) :
    maskCutoff d≤q := by
  let c := maskCutoff d
  let z := 2*Q
  have z0 : 0<z := by unfold z; omega
  change (44*Q)*(c+1)≤n at order
  have coarse : z*(22*(c+1))≤n := by
    calc
      _=(44*Q)*(c+1) := by
        unfold z
        calc
          _=(2*22)*Q*(c+1) := by ac_rfl
          _=_ := rfl
      _≤n := order
  have h : 22*(c+1)≤n/z := (Nat.le_div_iff_mul_le z0).mpr (Nat.mul_comm _ _ ▸ coarse)
  change 2*(n/z)≤22*q at cells
  change c≤q
  omega

end BHPT.SmallCore.MaskCoins
