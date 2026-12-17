module
public import BHPT.SmallCoreExceptionalLightScale

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open SafePairs Coins Nibble BlockEligibility.Weighted

namespace Tape
variable {Event Final : Type} {w k : Nat}

/-- All original registered light tests use the same physical trace,
with the variance budget computed at the actual surviving order. -/
theorem choose_priced {B : Rat} (T : Tape Event Final w k) (B0 : 0≤B)
    (tests : List (Test Event B)) (m r : Nat)
    (large : ((10:Nat)^55)^100≤m) (hi : m<(r+1)^100) (jump : B≤1/(11000*(r:Rat)))
    (means : ∀ e∈tests,∀ tr,T.run.Reached tr→((T.score e.val e.box).observed tr).2≤2)
    (many : tests.length≤m*m+2*m) :
    ∃ tr es last,T.run.Reached tr ∧ T.read tr=some (es,last) ∧
      ∀ e∈tests, let μ := ((T.score e.val e.box).observed tr).2
        let actual := rowMass es e.val
        (if e.below then μ-actual else actual-μ)<lightError := by
  let q := (2:Rat)^dyadicOrder m 0
  have q0 : 0<q := Rat.pow_pos (by decide)
  let bad (e : Test Event B) (tr : List (Fin w)) :=
    indicator (decide (lightError≤if e.below then -((T.score e.val e.box).observed tr).1
      else ((T.score e.val e.box).observed tr).1))
  have budget := actual_light_scale large hi B0 jump
  have cap (e : Test Event B) (he : e∈tests) : T.run.mean (bad e)≤2/q := by
    have pair := (T.score e.val e.box).signed_dyadic_tail lightError light_error_pos m 0 B0 budget.1
      (fun tr hw=>budget.2 _ (means e he tr hw))
    apply Rat.le_of_mul_le_mul_left _ q0
    rw [show q*(2/q)=2 by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt q0)]]
    cases sign : e.below
    · simpa only [bad,sign,Bool.false_eq_true,ite_false] using pair.1
    · simpa only [bad,sign,ite_true] using pair.2
  have min8 : 8≤m := by
    have e : 8≤((10:Nat)^55)^100 := by decide +kernel
    exact Nat.le_trans e large
  have count := light_test_count min8 many
  let failed (tr : List (Fin w)) := rowMass tests (fun e=>bad e tr)
  have top := rowMass_le tests _ (fun _=>2/q) cap
  rw [rowMass_const] at top
  have bill : (2/q)*(tests.length:Rat)<1 := by
    apply (Rat.mul_lt_mul_right q0).mp
    have e : (2/q)*(tests.length:Rat)*q=2*(tests.length:Rat) := by
      calc
        _=(2/q*q)*(tests.length:Rat) := by grind
        _=_ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    rw [e,Rat.one_mul]
    have count0 : 0≤(tests.length:Rat) := Rat.natCast_nonneg
    change 4*(tests.length:Rat)+1≤q at count
    grind
  have exp : T.run.mean failed<1 := by
    change T.run.mean (fun tr=>rowMass tests (fun e=>bad e tr))<1
    rw [Run.mean_sum]
    grind
  obtain ⟨tr,reached,good⟩ := T.run.exists_below failed 1 exp
  obtain ⟨es,last,read,_⟩ := T.exact_events tr reached
  refine ⟨tr,es,last,reached,read,?_⟩
  intro e em
  let obs := (T.score e.val e.box).observed tr
  have pass : (if e.below then -obs.1 else obs.1)<lightError := by
    apply Rat.not_le.mp
    intro badread
    have h := DiffuseOwner.test_not_too_large tests (fun j=>bad j tr)
      (fun j _=>by
        change 0≤indicator (decide (lightError≤if j.below then -((T.score j.val j.box).observed tr).1
          else ((T.score j.val j.box).observed tr).1))
        unfold indicator
        by_cases t : lightError≤if j.below then -((T.score j.val j.box).observed tr).1
            else ((T.score j.val j.box).observed tr).1 <;> simp [t] <;> decide) e em
    change bad e tr≤failed tr at h
    change lightError≤if e.below then -((T.score e.val e.box).observed tr).1
      else ((T.score e.val e.box).observed tr).1 at badread
    simp only [bad,decide_eq_true badread,indicator,ite_true] at h
    grind
  have total := (T.score e.val e.box).observed_parts tr reached
  rw [T.exact_score tr reached es last read e.val e.box] at total
  change obs.1+obs.2=rowMass es e.val at total
  change (if e.below then obs.2-rowMass es e.val else rowMass es e.val-obs.2)<lightError
  cases h : e.below <;> simp only [h,ite_true,Bool.false_eq_true,ite_false] at pass ⊢ <;> grind

end Tape

def charge (m v : Nat) : Rat := (v:Rat)/(11000*(m:Rat))

theorem light_charge_jump {m r v : Nat} (m0 : 0<m) (r0 : 0<r) (top : v*r≤m) :
    0≤charge m v ∧ charge m v≤1/(11000*(r:Rat)) := by
  let a := (11000:Rat)*(m:Rat)
  let b := (11000:Rat)*(r:Rat)
  have a0 : 0<a := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr m0)
  have b0 : 0<b := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr r0)
  change 0≤(v:Rat)/a ∧ (v:Rat)/a≤1/b
  constructor
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr a0))
  · apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos a0 b0)
    have la : (v:Rat)/a*(a*b)=(v:Rat)*b := by
      rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt a0)]
    have rb : (1:Rat)/b*(a*b)=a := by
      rw [Rat.mul_comm a b,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b0),Rat.one_mul]
    rw [la,rb]
    have s := Rat.natCast_le_natCast.mpr top
    rw [Rat.natCast_mul] at s
    have h := Rat.mul_le_mul_of_nonneg_left s (by decide : (0:Rat)≤11000)
    change (v:Rat)*b≤a
    rw [Rat.mul_comm (v:Rat),Rat.mul_assoc,Rat.mul_comm (r:Rat) (v:Rat)]
    exact h

end BHPT.SmallCore.ExceptionalSelected.Light
