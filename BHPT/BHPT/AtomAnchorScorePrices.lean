module
public import BHPT.AtomAnchorHostTail

@[expose] public section

/-! Per-step signed scores can use the real earlier labels,
while their fixed original source credits are identity-indexed.
The variance ledger consumes the sum of those credits on the
actual guest schedule, not a maximum per possible location. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A : NativeAnchorState D v O E} {W : List (Fin g)}

def nextSourcePrice (w : SourceWeight F) (Q : NativeAnchorState D v O E) (i : Fin g) : Nat :=
  if h : (Q.cur.A i).1<(D i).newOrder.length then w i ((D i).current (Q.cur.A i).1 h) else 0

theorem next_source_at {Q : NativeAnchorState D v O E} (w : SourceWeight F) (i : Fin g)
    (h : (Q.cur.A i).1<(D i).newOrder.length) :
    nextSourcePrice w Q i=w i ((D i).current (Q.cur.A i).1 h) := by
  simp only [nextSourcePrice,dite_eq_left h]

theorem actual_variance_price (R : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (w : SourceWeight F) (φ : Nat→Rat) (positive : ∀ b,0≤φ b) :
    ∀ tr,rawVariance (fun Q i => φ (nextSourcePrice w Q i)) R tr≤
      ((scheduledWeights D w W).map φ).sum := by
  induction R with
  | finish =>
    intro tr
    exact Rat.le_refl
  | draw Q i W hk row next ih =>
    intro tr
    have s := Q.cur.scheduled_weights_step w i W bal hk
    rw [s,List.map_cons,List.sum_cons]
    have non : 0≤φ (w i ((D i).current (Q.cur.A i).1 hk))+
        (List.map φ (scheduledWeights D w W)).sum := Rat.add_nonneg (positive _) (sum_nonneg _ _ (fun _ _ => positive _))
    cases tr with
    | nil => exact non
    | cons y tail =>
      by_cases h : 0<row.mass y
      · have pay := Q.cur.todo_balance_step good i bal (row.paid y h).val
        have b := ih y h pay tail
        simp only [rawVariance,dite_eq_left h,next_source_at w i hk]
        exact rat_add_le Rat.le_refl b
      · simpa only [rawVariance,dite_eq_right h] using non

theorem true_row_amplitude {Q : NativeAnchorState D v O E} {i hk} (R : Q.cur.AnchorRow i hk p)
    (f : Fin v→Rat) (C : Rat) (h : ∀ x,Box (f x) C) :
    ∀ x,Box (f x-rowMean R f) (C+C) := by
  have lb : -C≤rowMean R f := by
    have q := reveal_average_mono (fixedRow R) [] (fun _ => -C) f (fun u => (h u).1)
    rwa [reveal_average_const] at q
  have ub : rowMean R f≤C := by
    have q := reveal_average_mono (fixedRow R) [] f (fun _ => C) (fun u => (h u).2)
    rwa [reveal_average_const] at q
  intro x
  have d := (h x).add (show Box (-(rowMean R f)) C from (show Box (rowMean R f) C from ⟨lb,ub⟩).neg)
  simpa only [Rat.sub_eq_add_neg] using d

theorem true_row_variance {Q : NativeAnchorState D v O E} {i hk} (R : Q.cur.AnchorRow i hk p)
    (f : Fin v→Rat) (C : Rat) (C0 : 0≤C) (h : ∀ x,Box (f x) C) :
    let μ := rowMean R f
    rowMean R (fun x => (f x-μ)*(f x-μ))≤C*C := by
  have bound := reveal_variance_by_mass (fixedRow R) [] f (fun _ => C) C C0 h (fun _ => Rat.le_refl)
  rwa [reveal_average_const] at bound

/-- General predecessor-dependent signed score: the role list
can be fixed at the source while every allowed multiplier is
read at the actual current prefix. -/
theorem source_raw_calibration (R : NativeAnchorRun good p A W) (q : TailScale)
    (f : RawValue D v O E) (w : SourceWeight F) (C : Rat) (C0 : 0≤C)
    (amplitude : ∀ Q i x,Box (f Q i x) (C*(nextSourcePrice w Q i:Rat)))
    (width : ∀ (Q : NativeAnchorState D v O E) i,(C*(nextSourcePrice w Q i:Rat)+C*(nextSourcePrice w Q i:Rat))*q.scale≤1/2) :
    rawCalibration f
      (fun Q i => C*(nextSourcePrice w Q i:Rat)+C*(nextSourcePrice w Q i:Rat))
      (fun Q i => (C*(nextSourcePrice w Q i:Rat))*(C*(nextSourcePrice w Q i:Rat))) q.scale R := by
  induction R with
  | finish => trivial
  | draw Q i W hk row next ih =>
    let M := C*(nextSourcePrice w Q i:Rat)
    have M0 := Rat.mul_nonneg C0 (Rat.natCast_nonneg (a:=nextSourcePrice w Q i))
    exact ⟨true_row_amplitude row (f Q i) M (amplitude Q i),width Q i,
      Rat.mul_nonneg M0 M0,true_row_variance row (f Q i) M M0 (amplitude Q i),fun u h => by first | exact ih u h | exact ih u h width⟩

theorem paid_source_signed_tail (R : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (q : TailScale) (f : RawValue D v O E) (w : SourceWeight F) (C : Rat) (C0 : 0≤C)
    (amplitude : ∀ Q i x,Box (f Q i x) (C*(nextSourcePrice w Q i:Rat)))
    (width : ∀ (Q : NativeAnchorState D v O E) i,(C*(nextSourcePrice w Q i:Rat)+C*(nextSourcePrice w Q i:Rat))*q.scale≤1/2)
    (ledger : 2*q.scale*q.scale*(((scheduledWeights D w W).map (fun b : Nat => (C*(b:Rat))*(C*(b:Rat)))).sum)≤1/2) :
    q.cost*R.mean (fun _ tr => indicator (decide (q.error≤rawResidual f R tr)))≤2 := by
  apply R.native_raw_tail q f _ _ (R.source_raw_calibration q f w C C0 amplitude width)
  intro tr
  have b := R.actual_variance_price bal w (fun b : Nat => (C*(b:Rat))*(C*(b:Rat))) (fun b =>
    Rat.mul_nonneg (Rat.mul_nonneg C0 Rat.natCast_nonneg) (Rat.mul_nonneg C0 Rat.natCast_nonneg)) tr
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) q.scale0) q.scale0)) ledger

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
