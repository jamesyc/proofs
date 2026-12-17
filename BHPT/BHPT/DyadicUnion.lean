module
public import BHPT.DyadicTailScale

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {α β : Type} [DecidableEq α]

def dyadicLoss (N K : Nat) : Rat := 4/(2^dyadicOrder N K)

theorem dyadic_union_budget (N K m : Nat) (N2 : 2≤N) (le : m≤N^K) :
    (m:Rat)*(dyadicLoss N K+dyadicLoss N K)<1 := by
  let h := N.log2+1
  let P := (2^dyadicOrder N K : Nat)
  have big : N≤2^h := Nat.le_of_lt (Nat.lt_log2_self (n := N))
  have bound := Nat.le_trans le (Nat.pow_le_pow_left big K)
  rw [←Nat.pow_mul] at bound
  have Ppos : 0<P := Nat.pow_pos (by decide)
  have h2 : 2≤h := by
    have ln := (Nat.le_log2 (show N≠0 by omega) (k := 1)).mpr (by simpa using N2)
    change 2≤N.log2+1
    omega
  have diff4 : h*K+4≤dyadicOrder N K := by
    unfold dyadicOrder
    change h*K+4≤(K+3)*h
    have eq : (K+3)*h=h*K+3*h := by rw [Nat.add_mul,Nat.mul_comm K h]
    rw [eq]
    have w := Nat.mul_le_mul_left 3 h2
    omega
  have strict : 8*m<P := by
    have q : 8*m≤2^(h*K+3) := calc
      8*m = m*2^3 := by rw [show (2:Nat)^3=8 from by decide,Nat.mul_comm]
      _ ≤ 2^(h*K)*2^3 := Nat.mul_le_mul_right _ bound
      _ = _ := (Nat.pow_add ..).symm
    have pp : 2^(h*K+3)<P := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt q pp
  have pr : 0<(P:Rat) := Rat.natCast_pos.mpr Ppos
  have sr : (8*m:Nat)<P := strict
  have c := Rat.natCast_lt_natCast.mpr sr
  rw [Rat.natCast_mul] at c
  have expr : dyadicLoss N K=4/(P:Rat) := by simp [dyadicLoss,P,Rat.natCast_pow]
  have e := Rat.div_mul_cancel (a := (4:Rat)) (Rat.ne_of_gt pr)
  rw [expr,←Rat.mul_lt_mul_right pr]
  grind

/-- If each signed test pays at most a two-stage dyadic failure allowance,
one common raw sample achieves every bound. -/
theorem choose_dyadic (p : α→Rat) (L : List α) (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (N K : Nat) (T : List β) (f : β→(α→Bool)→Rat) (δ : β→Rat)
    (N2 : 2≤N) (count : T.length≤N^K)
    (tail : ∀ t∈T,∀ s,
      expectation p L (upperEvent (signed s (f t)) (expectation p L (signed s (f t))) (δ t))≤dyadicLoss N K) :
    ∃ ω∈outcomes L,∀ t∈T, -δ t<f t ω-expectation p L (f t) ∧
      f t ω-expectation p L (f t)<δ t := by
  apply choose_two_sided p L law T f δ (fun _ _ => dyadicLoss N K) tail
  rw [rat_sum_const]
  exact dyadic_union_budget N K T.length N2 count

end BHPT.Nibble
