module
public import BHPT.SmallCoreTinyForecast

@[expose] public section

/-! The checked forecasts of original normalized task weights equal
the potential's observations of the actual bounded load register.
Both masks use the very same physical selected host. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs
open Chronology (Ledger Task)
variable {F : Family b} {p r : Nat} {B : Rat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}

def physicalPair (P : SampleFactorial.PoolLayout b p) (scale : Nat) (B : Rat) (j : Fin r)
    (x y : Fin b) (S : Ledger F r) (t : Task F p r) (z : Fin b) : Rat :=
  if P.mask t.read.guest y then physicalRead scale B j x S t z else 0

theorem physical_pair_bounds (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r) (x y : Fin b)
    (S : Ledger F r) (t : Task F p r) (z : Fin b) :
    0≤physicalPair P scale B j x y S t z ∧ physicalPair P scale B j x y S t z≤B := by
  unfold physicalPair
  split
  · exact physical_read_bounds scale B B0 j x S t z
  · exact ⟨Rat.le_refl,B0⟩

def pairTest (P : SampleFactorial.PoolLayout b p) (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r)
    (x y : Fin b) : Test F p r B :=
  ⟨physicalPair P scale B j x y,physical_pair_bounds scale B B0 j x y,false⟩

theorem physical_read_eq (scale : Nat) (B : Rat) (j : Fin r) (x z : Fin b)
    (S : Ledger F r) (t : Task F p r)
    (same : t.read.weight=normalizedIncrement scale t j) (fit : t.read.weight≤B) :
    physicalRead scale B j x S t z=(if z=x then t.read.weight else 0) := by
  unfold physicalRead
  rw [←same]
  have m : min B t.read.weight=t.read.weight := by
    rw [Rat.min_def]
    split <;> grind
  rw [m]

theorem physical_pair_eq (scale : Nat) (B : Rat) (j : Fin r) (x y z : Fin b)
    (S : Ledger F r) (t : Task F p r)
    (same : t.read.weight=normalizedIncrement scale t j) (fit : t.read.weight≤B) :
    physicalPair P scale B j x y S t z=(if z=x ∧ P.mask t.read.guest y=true then t.read.weight else 0) := by
  unfold physicalPair
  rw [physical_read_eq _ _ _ _ _ _ _ same fit]
  cases P.mask t.read.guest y <;> simp

variable {a : Fin b} {stop : Ledger F r→Bool} {S : Ledger F r}
  {T : List (Task F p r)} {Q : Weighted.Run b T.length}
  {policy : Policy P mode F r} (D : Walk P mode a stop policy S T Q)

theorem read_matches (tr : List (Fin b)) (live : Q.Reached tr) (B0 : 0≤B) (scale : Nat) (j : Fin r) (x : Fin b)
    (same : ∀ t∈T,t.read.weight=normalizedIncrement scale t j) (fit : ∀ t∈T,t.read.weight≤B) :
    ((D.score B0 (physicalRead scale B j x) (physical_read_bounds scale B B0 j x)).observed tr).2=
      rowMass (D.entered tr) (fun V => V.forecast (fun _ t y => if y=x then t.read.weight else 0)) := by
  rw [D.observed_compensator tr live]
  apply rowMass_congr
  intro V hv
  unfold Entered.forecast
  apply V.row.law.average_eq
  intro y
  have entered := D.actual_task tr live V hv
  exact physical_read_eq _ _ _ _ _ _ _ (same _ entered) (fit _ entered)

theorem pair_matches (tr : List (Fin b)) (live : Q.Reached tr) (B0 : 0≤B) (scale : Nat) (j : Fin r) (x y : Fin b)
    (same : ∀ t∈T,t.read.weight=normalizedIncrement scale t j) (fit : ∀ t∈T,t.read.weight≤B) :
    ((D.score B0 (physicalPair P scale B j x y) (physical_pair_bounds scale B B0 j x y)).observed tr).2=
      rowMass (D.entered tr) (fun V =>
        V.forecast (fun _ t z => if z=x ∧ P.mask t.read.guest y=true then t.read.weight else 0)) := by
  rw [D.observed_compensator tr live]
  apply rowMass_congr
  intro V hv
  unfold Entered.forecast
  apply V.row.law.average_eq
  intro z
  have entered := D.actual_task tr live V hv
  exact physical_pair_eq _ _ _ _ _ _ _ _ (same _ entered) (fit _ entered)

def pairedWeight (P : SampleFactorial.PoolLayout b p) (x y : Fin b)
    (T : List (Task F p r)) (tr : List (Fin b)) : Rat :=
  rowMass (T.zip tr) (fun e => if e.2=x ∧ P.mask e.1.read.guest y=true then e.1.read.weight else 0)

theorem actual_pair {E : Ledger F r} {tr : List (Fin b)} {u : Rat}
    (scale : Nat) (j : Fin r) (x y : Fin b)
    (D : Program.Paid (P:=P) (mode:=mode) (stop:=stop) (physicalPair P scale B j x y) S T tr E u)
    (safe : stop E=false)
    (same : ∀ t∈T,t.read.weight=normalizedIncrement scale t j)
    (fit : ∀ t∈T,t.read.weight≤B) :
    u=pairedWeight P x y T tr := by
  induction D with
  | finish => rfl
  | freeze C L labels stopped =>
    rw [safe] at stopped
    contradiction
  | move C t L okay v labels E m tail ih =>
    unfold pairedWeight
    rw [List.zip_cons_cons]
    change physicalPair P scale B j x y C t v.val+m=
      (if v.val=x ∧ P.mask t.read.guest y=true then t.read.weight else 0)+pairedWeight P x y L labels
    rw [physical_pair_eq _ _ _ _ _ _ _ _ (same _ List.mem_cons_self) (fit _ List.mem_cons_self)]
    exact congrArg _ (ih safe (fun t h => same t (List.mem_cons_of_mem _ h)) (fun t h => fit t (List.mem_cons_of_mem _ h)))

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
