module
public import BHPT.SmallCoreAssistedProbeRates

@[expose] public section

namespace BHPT.SmallCore.Assisted
open Coins Nibble ForestRun

def enoughHits (B : List (Fin w)) : {n : Nat}→ForestRun w n→Prop
  | _, .finished => True
  | _, .draw A _ _ next => (1:Rat)/10≤forestHitMass A B ∧ ∀ a,enoughHits B (next a)

theorem adaptive_probe_step (A B : List (Fin w)) (enough : (1:Rat)/10≤forestHitMass A B)
    (Apos : 0<A.length) (c : Rat) (c0 : 0<c) (c1 : c≤1/2) (k : Nat)
    (size : (k:Rat)*c≤1/2) :
    forestAverage A (fun a => if a∈B then probe c^k else 1)≤base c^k := by
  rw [forestAverage_multiplier A B Apos]
  have p := rate_pos c c0 c1
  have r := probe_power_bound c k c0 c1 size
  have z : (0:Rat)≤c/20 := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt c0) (by decide +kernel)
  have ub : c/20≤1 := by
    have e : base c=1-c/20 := rfl
    grind
  have bern := bernoulli_minus (c/20) z ub k
  have mul := Rat.mul_le_mul_of_nonneg_right enough
    (show 0≤1-probe c^k from by
      have h := rat_pow_le_one (Rat.le_of_lt p.2.2.1) p.2.2.2 k
      grind)
  have upper : 1+(probe c^k-1)*forestHitMass A B≤1-(k:Rat)*(c/20) := by
    have t := Rat.mul_le_mul_of_nonneg_right r (show (0:Rat)≤1/10 by decide +kernel)
    grind
  exact Rat.le_trans upper bern

theorem adaptive_probe_moment (R : ForestRun w n) (B : List (Fin w)) (W : List Nat)
    (len : W.length=n) (adequate : enoughHits B R) (c : Rat) (c0 : 0<c) (c1 : c≤1/2)
    (weights : ∀ k∈W,(k:Rat)*c≤1/2) :
    R.mean (fun tr => probe c^(weightedHits B W tr))≤base c^(W.sum) := by
  induction R generalizing W with
  | finished =>
    have e : W=[] := List.length_eq_zero_iff.mp len
    subst W
    simp [mean,weightedHits]
  | @draw n A pos nd next ih =>
    rcases W with _ | ⟨b,L⟩
    · simp at len
    · have ln : L.length=n := by simpa only [List.length_cons,Nat.succ.injEq] using len
      let hd (a : Fin w) : Rat := if a∈B then probe c^b else 1
      have r := rate_pos c c0 c1
      have head0 (a : Fin w) : 0≤hd a := by
        unfold hd
        split
        · exact Rat.pow_nonneg (Rat.le_of_lt r.2.2.1)
        · decide
      have split (a : Fin w) (tr : List (Fin w)) :
          probe c^(weightedHits B (b::L) (a::tr))=hd a*probe c^(weightedHits B L tr) := by
        change probe c^((if a∈B then b else 0)+weightedHits B L tr)=_
        rw [pow_add_rat]
        by_cases h : a∈B <;> simp [h,hd]
      have E : forestAverage A.attach
          (fun a => (next a).mean (fun tr => probe c^(weightedHits B (b::L) (a.val::tr))))≤
          forestAverage A.attach (fun a => hd a.val*base c^(L.sum)) := by
        apply forestAverage_mono
        intro a _
        simp only [split,mean_scale]
        exact Rat.mul_le_mul_of_nonneg_left
          (ih a L ln (adequate.2 a) (fun t tm => weights t (List.mem_cons_of_mem _ tm))) (head0 a.val)
      rw [forestAverage_project A (fun a => hd a*base c^(L.sum))] at E
      have back : forestAverage A (fun a => hd a*base c^(L.sum))=
          base c^(L.sum)*forestAverage A hd := by
        rw [←forestAverage_scale]
        apply congrArg (forestAverage A)
        funext a
        exact Rat.mul_comm _ _
      rw [back] at E
      have result := Rat.mul_le_mul_of_nonneg_left
        (adaptive_probe_step A B adequate.1 pos c c0 c1 b (weights b List.mem_cons_self))
        (Rat.pow_nonneg (n:=L.sum) (Rat.le_of_lt r.1))
      change _≤base c^((b::L).sum)
      simp only [mean,List.sum_cons,pow_add_rat]
      exact Rat.le_trans E (by rw [Rat.mul_comm (base c ^ b) (base c ^ L.sum)]; exact result)

/-- A completely finite, rational upper bound for the probability of
an underweight common-compatibility test after the actual adaptive draw. -/
theorem adaptive_probe_tail (R : ForestRun w n) (B : List (Fin w)) (W : List Nat)
    (len : W.length=n) (adequate : enoughHits B R) (c : Rat) (c0 : 0<c) (c1 : c≤1/2)
    (weights : ∀ k∈W,(k:Rat)*c≤1/2) (q : Nat) (total : 1000*q≤W.sum) :
    (1+(44:Rat)*(q:Rat)*c)*
      R.mean (fun tr => indicator (decide (weightedHits B W tr<3*q)))≤1 := by
  let f := fun tr => indicator (decide (weightedHits B W tr<3*q))
  let p := R.mean f
  have bounds := rate_pos c c0 c1
  have r0 := Rat.le_of_lt bounds.2.2.1
  have u0 := Rat.le_of_lt bounds.1
  have p0 : 0≤p := by
    have f0 := mean_mono R (fun _ => 0) f (fun tr _ => by unfold f indicator; split <;> decide)
    rwa [mean_const] at f0
  have scale := mean_mono R (fun tr => probe c^(3*q)*f tr)
    (fun tr => probe c^(weightedHits B W tr)) (fun tr _ => by
      by_cases e : weightedHits B W tr<3*q
      · have le := pow_antitone _ r0 bounds.2.2.2 (Nat.le_of_lt e)
        simpa [f,indicator,e] using le
      · simp [f,indicator,e,Rat.pow_nonneg r0])
  rw [mean_scale] at scale
  have upper := Rat.le_trans (Rat.le_trans scale (adaptive_probe_moment R B W len adequate c c0 c1 weights))
    (pow_antitone _ u0 bounds.2.1 total)
  change probe c^(3*q)*p≤base c^(1000*q) at upper
  have big : base c^(120*q)≤probe c^(3*q) := by
    have powMul (s : Rat) (a b : Nat) : s^(a*b)=(s^a)^b := by
      induction b with
      | zero => simp
      | succ b ih => rw [Nat.mul_succ,pow_add_rat,ih,Rat.pow_succ,Rat.mul_comm]
    rw [show 120*q=40*(3*q) by omega,powMul]
    exact DiffuseOwner.rat_pow_mono
      (Rat.pow_nonneg (n:=40) u0) (fortieth_probe c c0 c1) (3*q)
  have below := Rat.mul_le_mul_of_nonneg_right big p0
  have low := Rat.le_trans below upper
  rw [show 1000*q=120*q+880*q by omega,pow_add_rat] at low
  have pBound : p≤base c^(880*q) := Rat.le_of_mul_le_mul_left low
    (Rat.pow_pos (n:=120*q) bounds.1)
  have u := inverse_bernoulli (c/20) (by
    rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt c0) (by decide +kernel))
    (show c/20≤1 from by have fp := bounds.1; change 0<1-c/20 at fp; grind) (880*q)
  have den : (1+(44:Rat)*(q:Rat)*c)≥0 := by
    have h := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤44) (Rat.natCast_nonneg (a:=q)))
      (Rat.le_of_lt c0)
    grind
  have h := Rat.mul_le_mul_of_nonneg_left pBound den
  have coeff : (1+((880*q:Nat):Rat)*(c/20))=1+(44:Rat)*(q:Rat)*c := by
    rw [Rat.natCast_mul]
    have e : c/20=c*(1/20:Rat) := by rw [Rat.div_def,Rat.div_def,Rat.one_mul]
    rw [e]
    grind
  change (1+((880*q:Nat):Rat)*(c/20))*base c^(880*q)≤1 at u
  rw [coeff] at u
  exact Rat.le_trans h u

end BHPT.SmallCore.Assisted
