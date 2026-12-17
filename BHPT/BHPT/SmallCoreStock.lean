module
public import BHPT.Rejoin

@[expose] public section

/-! The literal exceptional subfamily in the first reduction of the
aggregate-core theorem. Capacities refer to the original guest sizes. -/

namespace BHPT.SmallCore

/-- At reciprocal core scale `c`, a guest is active precisely when its
nonleaf excess fits within its own edge load. -/
def active (c : Nat) (T : Tree) : Bool :=
  decide (c * T.coreExcess ≤ T.size)

/-- Edge mass of the original exceptional guests, without normalization
or a per-guest upper bound on their degrees. -/
def exceptionalMass (c : Nat) (F : Family m) : Nat :=
  Series fun i => if active c (F i) then 0 else (F i).size

def activeMass (c : Nat) (F : Family m) : Nat :=
  Series fun i => if active c (F i) then (F i).size else 0

theorem mass_partition (c : Nat) (F : Family m) :
    activeMass c F + exceptionalMass c F = totalEdges F := by
  rw [activeMass, exceptionalMass, ← series_add]
  unfold totalEdges
  congr 1
  funext i
  cases active c (F i) <;> simp

theorem exceptionalMass_le (c : Nat) (F : Family m) :
    exceptionalMass c F ≤ c * coreStock F := by
  rw [exceptionalMass, coreStock, ← series_mul]
  apply series_le
  intro i
  unfold active
  split
  · exact Nat.zero_le _
  · rename_i bad
    simp only [decide_eq_true_eq] at bad
    omega

theorem aggregate_exceptional_budget (c e n : Nat) (F : Family m)
    (h : (e * c) * coreStock F ≤ n * n) :
    e * exceptionalMass c F ≤ n * n := by
  have h' := Nat.mul_le_mul_left e (exceptionalMass_le c F)
  rw [← Nat.mul_assoc] at h'
  exact Nat.le_trans h' h

end BHPT.SmallCore
