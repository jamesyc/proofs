module
public import BHPT.Martingale

@[expose] public section

namespace BHPT.Martingale

open RatBounds

namespace Experiment

/-- A deterministic bound on each conditional second moment. The jump width
is still tracked, but does not itself pay the variance credit. -/
inductive Variance : List (Nat×Rat) → Experiment → Prop where
  | stop : Variance [] .stop
  | flip {c : Nat} {u : Rat} {L : List (Nat×Rat)} {p : Rat} {a b : Int} {A B : Experiment}
      (p0 : 0≤p) (p1 : p≤1)
      (aBound : a.natAbs≤c) (bBound : b.natAbs≤c)
      (center : (1-p)*(a:Rat)+p*(b:Rat)=0)
      (nonneg : 0≤u)
      (second : (1-p)*(a:Rat)*(a:Rat)+p*(b:Rat)*(b:Rat)≤u)
      (left : Variance L A) (right : Variance L B) :
      Variance ((c,u)::L) (.flip p a b A B)

theorem Variance.valid {L : List (Nat×Rat)} {T : Experiment} (h : T.Variance L) :
    T.Valid (L.map Prod.fst) := by
  induction h with
  | stop => exact .stop
  | flip p0 p1 a b center _ _ _ _ iA iB => exact .flip p0 p1 a b center iA iB

theorem Variance.nonnegative {L : List (Nat×Rat)} {T : Experiment} (h : T.Variance L) :
    ∀ v∈L, 0≤v.2 := by
  induction h with
  | stop => simp
  | flip _ _ _ _ _ h0 _ _ _ iA _ =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h0
    · exact iA v hv

end Experiment

theorem power_exact_quadratic (z : Int) (s : Rat) (hs : 0≤s)
    (small : (z.natAbs:Rat)*s≤1/2) :
    (1+s)^z ≤ 1+(z:Rat)*s+2*s*s*(z:Rat)*(z:Rat) := by
  have e := int_power_upper z z.natAbs hs (Nat.le_refl _) small
  cases z with
  | ofNat n =>
    change (1+s)^(n:Int) ≤ 1+(n:Rat)*s+2*((n:Rat)*s)*((n:Rat)*s) at e
    change (1+s)^(n:Int) ≤ 1+(n:Rat)*s+2*s*s*(n:Rat)*(n:Rat)
    grind
  | negSucc n =>
    have ic : ((Int.negSucc n:Int):Rat) = -((n+1:Nat):Rat) := by
      rw [show Int.negSucc n = -((n+1:Nat):Int) by omega,Rat.intCast_neg,Rat.intCast_natCast]
    rw [ic] at e ⊢
    change (1+s)^Int.negSucc n ≤ 1+-((n+1:Nat):Rat)*s+
      2*(((n+1:Nat):Rat)*s)*(((n+1:Nat):Rat)*s) at e
    grind

def varianceCap (s u : Rat) : Rat := 2*s*s*u

def varianceExpense (s : Rat) (L : List (Nat×Rat)) : Rat :=
  (L.map fun v => 1+varianceCap s v.2).prod

theorem varianceExpense_pos (s : Rat) (L : List (Nat×Rat)) (hs : 0≤s)
    (nn : ∀ v∈L, 0≤v.2) : 0<varianceExpense s L := by
  induction L with
  | nil => change (0:Rat)<1; decide
  | cons x L ih =>
    have cx := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) hs) hs) (nn x (by simp))
    have h : 0<1+varianceCap s x.2 := by unfold varianceCap; grind
    exact Rat.mul_pos h (ih (fun v hv => nn v (List.mem_cons_of_mem x hv)))

theorem moment_bound_variance {T : Experiment} {L : List (Nat×Rat)} (hT : T.Variance L)
    (s : Rat) (hs : 0≤s) (small : ∀ p∈L, (p.1:Rat)*s≤1/2) :
    T.moment (1+s) ≤ varianceExpense s L := by
  induction hT with
  | stop => exact Rat.le_refl
  | @flip c u L p a b A B p0 p1 ac bc center u0 second hA hB iA iB =>
    let E := varianceExpense s L
    have q0 : 0<1+s := by grind
    have l0 := Rat.le_of_lt (Rat.zpow_pos (n := a) q0)
    have r0 := Rat.le_of_lt (Rat.zpow_pos (n := b) q0)
    have e0 : 0≤E := Rat.le_of_lt (varianceExpense_pos s L hs hA.nonnegative)
    have q := (Rat.le_iff_sub_nonneg _ _).mp p1
    have csm := small (c,u) (by simp)
    have shm x hx := small x (List.mem_cons_of_mem (c,u) hx)
    have ia := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ac) hs
    have ib := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bc) hs
    have xa := power_exact_quadratic a s hs (Rat.le_trans ia csm)
    have xb := power_exact_quadratic b s hs (Rat.le_trans ib csm)
    have qA := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (iA shm) l0)
      (Rat.mul_le_mul_of_nonneg_right xa e0)
    have qB := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (iB shm) r0)
      (Rat.mul_le_mul_of_nonneg_right xb e0)
    have main := Coins.rat_add_le (Rat.mul_le_mul_of_nonneg_left qA q)
      (Rat.mul_le_mul_of_nonneg_left qB p0)
    have ss : 0≤2*s*s := Rat.mul_nonneg (Rat.mul_nonneg (by decide) hs) hs
    have up := Rat.mul_le_mul_of_nonneg_left second ss
    have up' := Rat.mul_le_mul_of_nonneg_right up e0
    change (1-p)*((1+s)^a*A.moment (1+s)) + p*((1+s)^b*B.moment (1+s)) ≤
      (1+varianceCap s u)*E
    unfold varianceCap
    change _ ≤ (1-p)*((1+(a:Rat)*s+2*s*s*(a:Rat)*(a:Rat))*E) +
      p*((1+(b:Rat)*s+2*s*s*(b:Rat)*(b:Rat))*E) at main
    have he : (1-p)*((1+(a:Rat)*s+2*s*s*(a:Rat)*(a:Rat))*E) +
        p*((1+(b:Rat)*s+2*s*s*(b:Rat)*(b:Rat))*E) =
        E+(2*s*s*((1-p)*(a:Rat)*(a:Rat)+p*(b:Rat)*(b:Rat)))*E := by grind
    rw [he] at main
    grind

theorem tail_bound_variance {T : Experiment} {L : List (Nat×Rat)} (hT : T.Variance L)
    (s : Rat) (hs : 0≤s) (small : ∀ c∈L, (c.1:Rat)*s≤1/2) (t : Int) :
    (1+s)^t*T.mean (fun x => Coins.indicator (decide (t≤x))) ≤ varianceExpense s L := by
  have q0 : 0<(1+s : Rat) := by grind
  rw [← Experiment.mean_scale]
  have hf (x : Int) : (1+s)^t*Coins.indicator (decide (t≤x)) ≤ (1+s)^x := by
    by_cases hx : t≤x
    · simpa [Coins.indicator,hx] using int_power_mono s hs hx
    · simp only [Coins.indicator,decide_eq_true_eq,ite_eq_right hx,Rat.mul_zero]
      exact Rat.le_of_lt (Rat.zpow_pos q0)
  have e := Experiment.mean_mono hT.valid _ _ hf
  rw [← Experiment.moment_is_mean (1+s) (Rat.ne_of_gt q0)] at e
  exact Rat.le_trans e (moment_bound_variance hT s hs small)

def paidVariance (s : Rat) (L : List (Nat×Rat)) : Rat :=
  (L.map fun v => varianceCap s v.2).sum

theorem paidVariance_nonnegative (s : Rat) (L : List (Nat×Rat)) (hs : 0≤s)
    (nn : ∀ e∈L, 0≤e.2) : 0≤paidVariance s L := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a L ih =>
    exact Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) hs) hs)
      (nn a (List.mem_cons_self ..))) (ih (fun e he => nn e (List.mem_cons_of_mem a he)))

theorem variance_times_slack (s : Rat) (L : List (Nat×Rat)) (hs : 0≤s)
    (nn : ∀ e∈L, 0≤e.2) (small : paidVariance s L ≤ 1) :
    (1-paidVariance s L)*varianceExpense s L≤1 := by
  induction L with
  | nil => change ((1:Rat)-0)*1≤1; grind
  | cons a L ih =>
    let h := varianceCap s a.2
    let V := paidVariance s L
    have rest e he := nn e (List.mem_cons_of_mem a he)
    have n0 : 0≤h := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) hs) hs)
      (nn a (List.mem_cons_self ..))
    have s0 : 0≤V := paidVariance_nonnegative s L hs rest
    change h+V≤1 at small
    have tail := ih rest (by grind)
    have extra := Rat.mul_nonneg n0 (Rat.add_nonneg n0 s0)
    have e : (1-(h+V))*(1+h)≤1-V := by grind
    change (1-(h+V))*((1+h)*varianceExpense s L)≤1
    rw [← Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e
      (Rat.le_of_lt (varianceExpense_pos s L hs rest))) tail

theorem variance_expense_le_two (s : Rat) (L : List (Nat×Rat)) (hs : 0≤s)
    (nn : ∀ e∈L, 0≤e.2) (small : paidVariance s L≤1/2) :
    varianceExpense s L≤2 := by
  have cap := variance_times_slack s L hs nn (by grind)
  have lower : 1/2≤1-paidVariance s L := by grind
  have tail := Rat.mul_le_mul_of_nonneg_right lower (Rat.le_of_lt (varianceExpense_pos s L hs nn))
  grind

theorem tail_of_small_variance {T : Experiment} {L : List (Nat×Rat)} (hT : T.Variance L)
    (s : Rat) (hs : 0≤s) (small : ∀ c∈L, (c.1:Rat)*s≤1/2)
    (vsmall : paidVariance s L≤1/2) (t : Int) :
    (1+s)^t*T.mean (fun x => Coins.indicator (decide (t≤x))) ≤ 2 :=
  Rat.le_trans (tail_bound_variance hT s hs small t)
    (variance_expense_le_two s L hs hT.nonnegative vsmall)

end BHPT.Martingale
