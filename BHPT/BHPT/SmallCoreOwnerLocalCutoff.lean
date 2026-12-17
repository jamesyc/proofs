module
public import BHPT.SmallCoreOwnerPreplacement

@[expose] public section

namespace BHPT.SmallCore.DiffuseOwner

/-- Explicit translation of the local owner graph cutoff to the
even regular block size in the ordinary host order. -/
def ownerOrderCutoff (q : Nat) : Nat := (2*q)*ownerCutoff

theorem owner_in_even_block (q n : Nat) (q0 : 0<q) (large : ownerOrderCutoff q≤n) :
    Nonempty (OwnerDesign (SafePairs.evenBlock q n)) := by
  have p : 0<2*q := by omega
  have h : ownerCutoff≤n/(2*q) := (Nat.le_div_iff_mul_le p).mpr (by
    rw [Nat.mul_comm]
    exact large)
  apply owner_design
  unfold SafePairs.evenBlock
  omega

end BHPT.SmallCore.DiffuseOwner
