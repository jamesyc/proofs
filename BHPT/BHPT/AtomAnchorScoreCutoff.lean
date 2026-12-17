module
public import BHPT.SharedDyadicSize
public import BHPT.AtomAnchorScorePrices

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A : NativeAnchorState D v O E} {W : List (Fin g)}

def nativeLogRequest (K : Nat) (err A : Rat) : Rat := DyadicSize.cost K err A

def nativeSignedCutoff (K : Nat) (err A : Rat) : Nat := DyadicSize.cutoff K err A

theorem native_log_room (K : Nat) (err A : Rat) (v : Nat) (size : nativeSignedCutoff K err A≤v) :
    16≤v.log2 ∧ nativeLogRequest K err A≤(v.log2:Rat) :=
  DyadicSize.logCut_spec (nativeLogRequest K err A) v size

theorem native_signed_size_budget (K : Nat) (err z : Rat) (e0 : 0<err) (z0 : 0≤z)
    (above : nativeSignedCutoff K err z≤v) :
    let q := dyadicScale v K err e0
    q.scale*(z/(v.log2:Rat)^3)≤1/2 ∧ 2*q.scale*q.scale*(z/(v.log2:Rat)^3)≤1/2 ∧
      q.scale*(z/(v:Rat))≤1/2 ∧ 2*q.scale*q.scale*(z/(v:Rat))≤1/2 := by
  have h := DyadicSize.ready K err z v above
  exact dyadic_budget v K err z e0 z0 h.1 h.2

/-- The public tail threshold depends only on the graph order,
polynomial test exponent and normalized error/credit constants.
It has no dependence on the auxiliary denominator grid. -/
theorem native_signed_source_dyadic (R : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (K : Nat) (err z C : Rat) (e0 : 0<err) (z0 : 0≤z) (C0 : 0≤C)
    (large : nativeSignedCutoff K err z≤v)
    (f : RawValue D v O E) (w : SourceWeight F)
    (amplitude : ∀ Q i x,Box (f Q i x) (C*(nextSourcePrice w Q i:Rat)))
    (jump : ∀ (Q : NativeAnchorState D v O E) i,C*(nextSourcePrice w Q i:Rat)+C*(nextSourcePrice w Q i:Rat)≤z/(v.log2:Rat)^3)
    (variance : (((scheduledWeights D w W).map (fun b : Nat => (C*(b:Rat))*(C*(b:Rat)))).sum)≤z/(v.log2:Rat)^3) :
    (2:Rat)^dyadicOrder v K*R.mean (fun _ tr => indicator (decide (err≤rawResidual f R tr)))≤2 := by
  let q := dyadicScale v K err e0
  have us := native_signed_size_budget (v:=v) K err z e0 z0 large
  have t := R.paid_source_signed_tail bal q f w C C0 amplitude
    (fun Q i => by
      have x := Rat.mul_le_mul_of_nonneg_right (jump Q i) q.scale0
      have y := us.1
      change q.scale*(z/(v.log2:Rat)^3)≤1/2 at y
      rw [Rat.mul_comm] at y
      exact Rat.le_trans x y)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left variance
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) q.scale0) q.scale0)) us.2.1)
  rwa [dyadic_cost v K err e0] at t

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
