module
public import BHPT.PathCaseP3MarkEnergy
public import BHPT.AtomBulkFinishSignal

@[expose] public section

/-! Preserve the exact outer P3 marks through native pin merge and
ordinary color. No marks are resampled at either conditional stage. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g c : Nat}

def p3Signal {ι α : Type} [DecidableEq α] (I : List ι)
    (M : ι→Bool) (coef : ι→Rat) (W : ι→BulkWire v g c)
    (signal : BulkWire v g c→ReadTerm α) (ω : α→Bool) : Rat :=
  (I.map fun i=>if M i then coef i*(signal (W i)).eval ω else 0).sum

theorem p3_signal_mean {ι α : Type} [DecidableEq α] (I : List ι)
    (M : ι→Bool) (coef : ι→Rat) (W : ι→BulkWire v g c)
    (signal : BulkWire v g c→ReadTerm α) (U : List α) (p : α→Rat) :
    expectation p U (p3Signal I M coef W signal) =
      (I.map fun i=>if M i then coef i*expectation p U (signal (W i)).eval else 0).sum := by
  unfold p3Signal
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases M i <;> simp only [Bool.false_eq_true,ite_false,ite_true,exp_const,exp_scale]

variable {ι : Type} (I : List ι) (W : ι→BulkWire v g c)
    (rawMark : ι→List (RawAddress v g×Bool)) (coef : ι→Rat)
    (P : BulkPaint v g c) (d : Nat) (ω : Address v g→Bool)

def paidMarks (i : ι) := takes (rawMark i) (raw ω)

theorem p3_late_mean (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool) :
    expectation (colorTapeProb P.stock) (colorTapeAddresses P.stock (allNativePorts v g))
      (p3Signal I (paidMarks rawMark ω) coef W (BulkWire.late P d (realKeep ω) w)) =
        p3Signal I (paidMarks rawMark ω) coef W (BulkWire.middle P d (realKeep ω)) w := by
  rw [p3_signal_mean]
  simp only [BulkWire.late_mean,p3Signal]

theorem p3_middle_bias (s lo e : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds) :
    let k := realKeep ω
    let L := planAddresses (bulkPlanSize P k) P.rounds
    let marked := paidMarks rawMark ω
    Box (expectation (planProb s) L (p3Signal I marked coef W (BulkWire.middle P d k)) -
        p3Signal I marked coef W (BulkWire.early P) k)
      (e*(I.map fun i=>if marked i then (coef i).abs else 0).sum) := by
  let k := realKeep ω
  let marked := paidMarks rawMark ω
  let mid (i : ι) := if marked i then coef i*BulkWire.midMean P d k s (W i) else 0
  let early (i : ι) := if marked i then coef i*(BulkWire.early P (W i)).eval k else 0
  let err (i : ι) := e*(if marked i then (coef i).abs else 0)
  have h i (_ : i∈I) : Box (mid i-early i) (err i) := by
    cases b : marked i
    · simp only [mid,early,err,b,Bool.false_eq_true,ite_false,Rat.mul_zero,Rat.sub_self]
      exact ⟨by decide,by decide⟩
    · have x := (Box.abs_self (coef i)).mul
        (BulkWire.midMean_close P d k s lo e s0 s1 lo0 low e0 gain (W i))
      rw [show ∀ a b c : Rat,a*(b-c)=a*b-a*c by intros;grind,Rat.mul_comm ((coef i).abs)] at x
      simpa only [mid,early,err,b,ite_true] using x
  have z := sum_box I _ _ h
  rw [rat_sum_map_sub,rat_sum_map_scale] at z
  dsimp only
  rw [p3_signal_mean]
  exact z

end BHPT.PathCase.RawThin
