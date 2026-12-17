module
public import BHPT.SmallCoreRegularAssembly
public import BHPT.SmallCoreRegularConstants

@[expose] public section

namespace BHPT.SmallCore.Regular
open DiffuseOwner.SampleSchedule.Plan

def intensity (R : Nat) := 8*coreDen (BlockClass.blockQ R) R
def threshold (R : Nat) := max (orderBound R) (intensity R)

theorem bounded_core {n R : Nat} (pos : 0<R) (scale : intensity R≤n) :
    4*(n/intensity R)+1≤coreBudget n R := by
  let D := coreDen (BlockClass.blockQ R) R
  have dpos : 0<D := Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.pow_pos pos)) (BlockClass.blockQ_pos pos)
  have cpos : 0<n/intensity R := Nat.div_pos scale (Nat.mul_pos (by decide) dpos)
  apply (Nat.le_div_iff_mul_le dpos).mpr
  have a : 4*(n/intensity R)+1≤n/intensity R*8 := by omega
  refine Nat.le_trans (Nat.mul_le_mul_right D a) ?_
  rw [Nat.mul_assoc]
  exact Nat.div_mul_le_self n _

/-- Explicit order and core budget for the regular base, with the
unrestricted mass allowance still adjustable downwards for later stages. -/
theorem compile_regular {F : Family g} {J : Fin g→Bool} {o n R κ : Nat}
    {δ β β' ε : Rat} (u : Ledger F J n (n/intensity R) o ε) (r : Rates R κ δ β β' ε)
    (large : threshold R≤n) :
    Nonempty (Dispatched (sort_family F) (sortedMarks F J) n (lastBin o n) R κ
      δ β β' (passive o n)) := by
  have big := r.big
  exact dispatch u r (Nat.le_trans (Nat.le_max_left _ _) large)
    (bounded_core (by omega) (Nat.le_trans (Nat.le_max_right _ _) large))

namespace Paper
theorem compile {F : Family g} {J : Fin g→Bool} {o n : Nat} {ε : Rat}
    (u : Ledger F J n (n/intensity R) o ε) (small : ε≤allowance)
    (large : threshold R≤n) :
    Nonempty (Dispatched (sort_family F) (sortedMarks F J) n (lastBin o n) R κ
      δ farRate nearRate (passive o n)) :=
  compile_regular u (rates small) large
end Paper
end BHPT.SmallCore.Regular
