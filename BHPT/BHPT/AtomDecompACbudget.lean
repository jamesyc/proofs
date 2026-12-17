module
public import BHPT.AtomDecompACrows

@[expose] public section

/-! Only the number of distinct coefficient lists supplied to a slot
matters here, not cardinality of the type of all rational functions. -/
namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Nibble
variable {g v K c : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    (S : BulkSeed R v c)

theorem polynomial (W : Tests R v) {N d : Nat} (n : 2≤N)
    (guests : g≤2*N) (hosts : v≤N) (width : ∀ y,(W y).length≤N^d) :
    (S.inventory W).length ≤ N^(d+5) := by
  have p : 0<N := Nat.lt_of_lt_of_le (by decide) n
  have a : N^d≤N^(d+1) := Nat.pow_le_pow_right p (Nat.le_succ d)
  have b : N≤N^(d+1) :=
    by simpa only [Nat.pow_one] using Nat.pow_le_pow_right p (by omega : 1≤d+1)
  have q : N^d+v≤N^(d+2) := by
    have m := Nat.add_le_add a (Nat.le_trans hosts b)
    rw [←Nat.mul_two] at m
    exact Nat.le_trans m (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ n)
  apply Nat.le_trans (S.inventory_size W _ width)
  apply Nat.le_trans (Nat.mul_le_mul guests (Nat.mul_le_mul hosts q))
  calc
    2*N*(N*N^(d+2)) ≤ N*N*(N*N^(d+2)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n)
    _ = N^(d+5) := by
      rw [show d+5=d+2+3 by omega,Nat.pow_add N (d+2),Nat.pow_succ N 2,
        Nat.pow_succ N 1,Nat.pow_one]
      ac_rfl

end BHPT.AtomPrep.PinMerge.BulkSeed
