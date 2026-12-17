module
public import BHPT.AtomDecompWguest

@[expose] public section

/-! One eighth of the probability space is enough for any
polynomial number of these two-sided tests. Other simultaneous
menus on the same actual tape may be included at their own prices. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Nibble Coins

theorem poly_cover {N : Nat} (big : 16≤N.log2) (e : Nat) :
    32*N^e≤2^dyadicOrder N e := by
  have nz : N≠0 := by intro eq; simp [eq,Nat.log2_zero] at big
  have up : N≤2^(N.log2+1) := Nat.le_of_lt (Nat.lt_of_not_ge (fun h =>
    (Nat.not_succ_le_self N.log2) ((Nat.le_log2 nz).mpr h)))
  have b : 32≤2^(3*(N.log2+1)) := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 5≤3*(N.log2+1))
  rw [dyadicOrder,Nat.add_mul,Nat.pow_add,Nat.mul_comm 32,Nat.mul_comm e,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left up _) b

theorem poly_price {N e m : Nat} (big : 16≤N.log2) (few : m≤N^e)
    {z : Rat} (z0 : 0<z) :
    (m:Rat)*((dyadicScale N e z z0).loss+(dyadicScale N e z z0).loss)≤1/8 := by
  have cost := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (Nat.mul_le_mul_left 32 few) (poly_cover big e))
  rw [Rat.natCast_mul,Rat.natCast_pow] at cost
  change 32*(m:Rat)≤(2:Rat)^dyadicOrder N e at cost
  let d := (2:Rat)^dyadicOrder N e
  have p : 0<d := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ p
  rw [TailScale.loss,dyadic_cost]
  change (m:Rat)*(2/d+2/d)*d≤1/8*d
  have h : 2/d*d=2 := Rat.div_mul_cancel (Rat.ne_of_gt p)
  change 32*(m:Rat)≤d at cost
  rw [Rat.mul_assoc,Rat.add_mul,h]
  grind

end BHPT.AtomPrep.PinSample.Meter

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Nibble Coins PinSample PinSample.Meter
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

theorem poly_debit {ι : Type} {N e : Nat} (T : List ι) (P : ι→PinArray H)
    {z : Rat} (z0 : 0<z) (safe : ∀ t,(P t).Safe (dyadicScale N e z z0))
    (big : 16≤N.log2) (few : T.length≤N^e) :
    ((T.map fun t => B.signedWatch (P t) _ (safe t)).map Alarm.cost).sum≤1/8 := by
  rw [List.map_map]
  let q := dyadicScale N e z z0
  change (T.map fun _ => q.loss+q.loss).sum≤1/8
  rw [rat_sum_const]
  exact poly_price big few z0

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
