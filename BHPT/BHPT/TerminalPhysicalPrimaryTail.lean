module
public import BHPT.TerminalPhysicalPrimary

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble Binary
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
    {A : NativeAnchorState D v O E} {W : List (Fin g)}

/-- Each real draw visits at most one of the two distinct endpoint
hosts. Both directional fares are measured in one signed score. -/
def twoHostValue (x y : Fin v) (a b : PastValue D v O E) : RawValue D v O E :=
  fun Q i u => fixedHostValue x a Q i u+fixedHostValue y b Q i u

theorem two_host_residual (N : NativeAnchorRun good p A W) (x y : Fin v)
    (a b : PastValue D v O E) (tr : Trace v) :
    rawResidual (twoHostValue x y a b) N tr=
      rawResidual (fixedHostValue x a) N tr+rawResidual (fixedHostValue y b) N tr := by
  induction N generalizing tr with
  | finish => simp only [rawResidual,Rat.zero_add]
  | draw Q i tail hk row next ih =>
    cases tr with
    | nil => simp only [rawResidual,Rat.zero_add]
    | cons u U =>
      unfold rawResidual
      split
      · rename_i h
        rw [ih u h U]
        have m : rowMean row (twoHostValue x y a b Q i)=
            rowMean row (fixedHostValue x a Q i)+rowMean row (fixedHostValue y b Q i) :=
          reveal_average_add (fixedRow row) [] _ _
        rw [m]
        simp only [twoHostValue]
        grind
      · exact Rat.zero_add 0 |>.symm

private theorem two_host_range (x y : Fin v) (ne : x≠y) (a b : PastValue D v O E)
    (Q : NativeAnchorState D v O E) (i : Fin g) (M : Rat)
    (s : 0≤a Q i ∧ a Q i≤M) (t : 0≤b Q i ∧ b Q i≤M) (u : Fin v) :
    0≤twoHostValue x y a b Q i u ∧ twoHostValue x y a b Q i u≤M := by
  by_cases j : u=x
  · subst u
    simpa [twoHostValue,fixedHostValue,givenHostWeight,ne,Rat.add_zero] using s
  by_cases k : u=y
  · simpa only [twoHostValue,fixedHostValue,givenHostWeight,ite_eq_right j,ite_eq_left k,
      Rat.zero_add] using t
  simp only [twoHostValue,fixedHostValue,givenHostWeight,ite_eq_right j,ite_eq_right k,Rat.zero_add]
  exact ⟨Rat.le_refl,Rat.le_trans s.1 s.2⟩

private theorem two_host_square (x y : Fin v) (ne : x≠y) (a b : PastValue D v O E)
    (Q : NativeAnchorState D v O E) (i : Fin g) (u : Fin v) :
    twoHostValue x y a b Q i u*twoHostValue x y a b Q i u=
      givenHostWeight x (a Q i*a Q i) u+givenHostWeight y (b Q i*b Q i) u := by
  by_cases j : u=x
  · subst u
    simp [twoHostValue,fixedHostValue,givenHostWeight,ne,Rat.add_zero]
  by_cases k : u=y
  · subst u
    simp [twoHostValue,fixedHostValue,givenHostWeight,Ne.symm ne,Rat.zero_add]
  · simp [twoHostValue,fixedHostValue,givenHostWeight,j,k,Rat.zero_add]

def twoHostVariance (a b : PastValue D v O E) (p : Rat) : PastValue D v O E :=
  fun Q i => p*(a Q i*a Q i+b Q i*b Q i)

theorem two_host_calibration (N : NativeAnchorRun good p A W) (q : TailScale)
    (x y : Fin v) (ne : x≠y) (a b M : PastValue D v O E) (p0 : 0≤p)
    (ba : ∀ Q i,0≤a Q i ∧ a Q i≤M Q i) (bb : ∀ Q i,0≤b Q i ∧ b Q i≤M Q i)
    (small : ∀ (Q : NativeAnchorState D v O E) i,M Q i*q.scale≤1/2) :
    rawCalibration (twoHostValue x y a b) M (twoHostVariance a b p) q.scale N := by
  induction N with
  | finish => trivial
  | draw Q i tail hk row next ih =>
    let f := twoHostValue x y a b Q i
    have bounds := two_host_range x y ne a b Q i (M Q i) (ba Q i) (bb Q i)
    have μ0 : 0≤rowMean row f := by
      have m := reveal_average_mono (fixedRow row) [] (fun _ => 0) f (fun u => (bounds u).1)
      rwa [reveal_average_const] at m
    have μ1 : rowMean row f≤M Q i := by
      have m := reveal_average_mono (fixedRow row) [] f (fun _ => M Q i) (fun u => (bounds u).2)
      rwa [reveal_average_const] at m
    have a0 := (ba Q i).1
    have b0 := (bb Q i).1
    have a2 := Rat.mul_nonneg a0 a0
    have b2 := Rat.mul_nonneg b0 b0
    have v0 := Rat.mul_nonneg p0 (Rat.add_nonneg a2 b2)
    refine ⟨fun u=>⟨by have h := (bounds u).1; grind,by have h := (bounds u).2; grind⟩,
      small Q i,v0,?_,ih⟩
    change revealAverage (fixedRow row) [] (fun u=>(f u-rowMean row f)*(f u-rowMean row f))≤_
    have var := reveal_variance_exact (fixedRow row) [] f
    dsimp only at var
    unfold rowMean
    rw [var,show (fun u=>f u*f u)=
      (fun u=>givenHostWeight x (a Q i*a Q i) u+givenHostWeight y (b Q i*b Q i) u) from
      funext (two_host_square x y ne a b Q i),reveal_average_add,given_host_expectation,given_host_expectation]
    have ax := Rat.mul_le_mul_of_nonneg_right (row.bounds x).2 a2
    have bx := Rat.mul_le_mul_of_nonneg_right (row.bounds y).2 b2
    have μ2 := Rat.mul_nonneg μ0 μ0
    change row.mass x*(a Q i*a Q i)+row.mass y*(b Q i*b Q i)-rowMean row f*rowMean row f≤
      p*(a Q i*a Q i+b Q i*b Q i)
    grind

/-- Pay variance only at the two actual receiving addresses. The
price ledger is the original source book, reused without a new
sample and without taking absolute values of final directional
deviations. -/
theorem paid_two_host_tail (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (q : TailScale) (x y : Fin v) (ne : x≠y) (a b : PastValue D v O E)
    (w : SourceWeight F) (C : Rat) (C0 : 0≤C) (p0 : 0≤p)
    (ba : ∀ Q i,0≤a Q i ∧ a Q i≤C*(nextSourcePrice w Q i:Rat))
    (bb : ∀ Q i,0≤b Q i ∧ b Q i≤C*(nextSourcePrice w Q i:Rat))
    (small : ∀ (Q : NativeAnchorState D v O E) i,C*(nextSourcePrice w Q i:Rat)*q.scale≤1/2)
    (ledger : 2*q.scale*q.scale*(((scheduledWeights D w W).map fun k : Nat =>
       (2*p)*((C*(k:Rat))*(C*(k:Rat)))).sum)≤1/2) :
    q.cost*N.mean (fun _ tr => indicator (decide (q.error≤rawResidual (twoHostValue x y a b) N tr)))≤2 := by
  apply N.native_raw_tail q _ _ _ (N.two_host_calibration q x y ne a b
      (fun Q i=>C*(nextSourcePrice w Q i:Rat)) p0 ba bb small)
  intro tr
  let fee (k : Nat) := (2*p)*((C*(k:Rat))*(C*(k:Rat)))
  have a' (Q : NativeAnchorState D v O E) (i : Fin g) : twoHostVariance a b p Q i≤fee (nextSourcePrice w Q i) := by
    have x := ba Q i
    have y := bb Q i
    have k := Rat.mul_nonneg C0 (show 0≤(nextSourcePrice w Q i:Rat) from Rat.natCast_nonneg)
    have x2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right x.2 x.1) (Rat.mul_le_mul_of_nonneg_left x.2 k)
    have y2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right y.2 y.1) (Rat.mul_le_mul_of_nonneg_left y.2 k)
    unfold twoHostVariance fee
    have h := Rat.mul_le_mul_of_nonneg_left (rat_add_le x2 y2) p0
    grind
  have bound (R : NativeAnchorRun good p A W) (tr : Trace v) :
      rawVariance (twoHostVariance a b p) R tr≤rawVariance (fun Q i=>fee (nextSourcePrice w Q i)) R tr := by
    clear bal ledger
    induction R generalizing tr with
    | finish => exact Rat.le_refl
    | draw Q i tail hk row next ih =>
      cases tr with
      | nil => exact Rat.le_refl
      | cons u L =>
        unfold rawVariance
        split
        · rename_i h
          exact rat_add_le (a' Q i) (ih u h (next u h) L)
        · exact Rat.le_refl
  have v0 (k : Nat) : 0≤fee k := by
    have s := Rat.mul_nonneg C0 (show 0≤(k:Rat) from Rat.natCast_nonneg)
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) p0) (Rat.mul_nonneg s s)
  have r := Rat.le_trans (bound N tr) (N.actual_variance_price bal w fee v0 tr)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) q.scale0) q.scale0)) ledger

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor AtomDecomposition Decomp FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (H : BulkBoard R v c)
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    {limit : Fin g→Nat}

/-- Exact same-edge total, retaining the two directional source
fares and one joint signed residual. If the physical mask rejects
the edge, both leading arrivals instead vanish. -/
theorem paired_arrivals_reached (cost : D.Costed w v limit)
    (N : NativeAnchorRun good p A W) {tr : Trace v} (reach : N.Reaches P tr)
    (label : H.label=P.cur.label) (f : Edge v)
    (keep : f.low∉H.ground.banned (.inl f.high)) :
    let a := H.measuredArrivalFare f.low f.high
    let b := H.measuredArrivalFare f.high f.low
    H.arrivalMeasure f.low f.high + H.arrivalMeasure f.high f.low =
      (A.cur.realizedFare a f.high+A.cur.realizedFare b f.low)+
      (fareMean a f.high N tr+fareMean b f.low N tr)+
      rawResidual (twoHostValue f.high f.low (nextFare a) (nextFare b)) N tr := by
  dsimp only
  have converse : f.high∉H.ground.banned (.inl f.low) := fun h => keep (H.ground.flip _ _ h)
  unfold arrivalMeasure
  rw [ite_eq_left keep,ite_eq_left converse,H.arrivals_reached cost N reach label,
    H.arrivals_reached cost N reach label f.high f.low,N.two_host_residual]
  grind

theorem blocked_arrival_pair (f : Edge v) (blocked : f.low∈H.ground.banned (.inl f.high)) :
    H.arrivalMeasure f.low f.high+H.arrivalMeasure f.high f.low=0 := by
  classical
  have both := H.ground.flip _ _ blocked
  unfold arrivalMeasure
  rw [ite_eq_right (fun h=>h blocked),ite_eq_right (fun h=>h both),Rat.zero_add]

theorem paid_arrival_pair_tail (cost : D.Costed w v limit)
    (recrop : D.Recrop U) (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (q : TailScale) (f : Edge v) (p0 : 0≤p)
    (small : ∀ (Q : NativeAnchorState D v O E) i,(H.floor⁻¹*H.amp)*(nextSourcePrice (fun j => U.fixedTest j []) Q i:Rat)*q.scale≤1/2)
    (ledger : 2*q.scale*q.scale*(((scheduledWeights D (fun i => U.fixedTest i []) W).map fun k : Nat =>
       (2*p)*(((H.floor⁻¹*H.amp)*(k:Rat))*((H.floor⁻¹*H.amp)*(k:Rat)))).sum)≤1/2) :
    q.cost*N.mean (fun _ tr => indicator (decide (q.error≤rawResidual
      (twoHostValue f.high f.low (nextFare (H.measuredArrivalFare f.low f.high))
        (nextFare (H.measuredArrivalFare f.high f.low))) N tr)))≤2 := by
  have C0 : 0≤H.floor⁻¹*H.amp := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr H.bank.positive))
    (Rat.le_trans (by decide : (0:Rat)≤1) H.window.constant)
  apply N.paid_two_host_tail bal q f.high f.low f.low_ne_high.symm _ _ _ _ C0 p0 _ _ small ledger
  all_goals
    intro Q i
    unfold nextSourcePrice nextFare
    split
    · exact H.original_arrival_price recrop cost _ _ _ _
    · rw [Rat.natCast_ofNat,Rat.mul_zero]
      exact ⟨Rat.le_refl,Rat.le_refl⟩

end BHPT.AtomPrep.PinMerge.BulkBoard
