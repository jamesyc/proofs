module
public import BHPT.RatBounds

@[expose] public section

/-! Finite two-branch martingales with integer increments are sufficient
after clearing finitely many rational denominators. -/
namespace BHPT.Martingale

open RatBounds

inductive Experiment where
  | stop
  | flip (p : Rat) (low high : Int) (left right : Experiment)

namespace Experiment

def mean : Experiment → (Int → Rat) → Rat
  | .stop, f => f 0
  | .flip p a b A B, f =>
    (1-p)*A.mean (fun x => f (a+x)) + p*B.mean (fun x => f (b+x))

def moment (q : Rat) : Experiment → Rat
  | .stop => 1
  | .flip p a b A B =>
    (1-p)*(q^a*A.moment q) + p*(q^b*B.moment q)

inductive Valid : List Nat → Experiment → Prop where
  | stop : Valid [] .stop
  | flip {c : Nat} {L : List Nat} {p : Rat} {a b : Int} {A B : Experiment}
      (p0 : 0≤p) (p1 : p≤1)
      (aBound : a.natAbs≤c) (bBound : b.natAbs≤c)
      (center : (1-p)*(a:Rat)+p*(b:Rat)=0)
      (left : Valid L A) (right : Valid L B) :
      Valid (c::L) (.flip p a b A B)

theorem mean_scale (T : Experiment) (f : Int→Rat) (c : Rat) :
    T.mean (fun x => c*f x)=c*T.mean f := by
  induction T generalizing f with
  | stop => rfl
  | flip p a b A B hA hB =>
    simp only [mean,hA,hB]
    grind

theorem mean_mono {T : Experiment} {L : List Nat} (hT : Valid L T) (f g : Int→Rat)
    (h : ∀ x, f x≤g x) : T.mean f ≤ T.mean g := by
  induction hT generalizing f g with
  | stop => exact h 0
  | flip p0 p1 _ _ _ _ _ ihA ihB =>
    change _ * (mean _ _) + _ * (mean _ _) ≤ _ * (mean _ _) + _ * (mean _ _)
    have p0' := (Rat.le_iff_sub_nonneg _ _).mp p1
    exact Coins.rat_add_le
      (Rat.mul_le_mul_of_nonneg_left (ihA _ _ (fun x => h _)) p0')
      (Rat.mul_le_mul_of_nonneg_left (ihB _ _ (fun x => h _)) p0)

theorem moment_is_mean (q : Rat) (ne : q≠0) (T : Experiment) :
    T.moment q = T.mean (fun x => q^x) := by
  induction T with
  | stop => exact (Rat.zpow_zero q).symm
  | flip p a b A B ihA ihB =>
    simp only [moment,mean,ihA,ihB,Rat.zpow_add ne,mean_scale]

end Experiment

def cap (s : Rat) (c : Nat) : Rat := 2*((c:Rat)*s)*((c:Rat)*s)
def varianceBudget (s : Rat) (L : List Nat) : Rat := (L.map (cap s)).sum
def expense (s : Rat) (L : List Nat) : Rat := (L.map (fun c => 1+cap s c)).prod

theorem cap_nonneg (s : Rat) (c : Nat) (hs : 0≤s) : 0≤cap s c := by
  unfold cap
  have h := nat_mul_nonneg c hs
  exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) h) h

theorem expense_pos (s : Rat) (L : List Nat) (hs : 0≤s) : 0<expense s L := by
  induction L with
  | nil => change (0:Rat)<1; decide
  | cons c L ih =>
    change 0<(1+cap s c)*expense s L
    have h := cap_nonneg s c hs
    exact Rat.mul_pos (by grind) ih

theorem budget_nonneg (s : Rat) (L : List Nat) (hs : 0≤s) :
    0≤varianceBudget s L := by
  induction L with
  | nil => exact Rat.le_refl
  | cons c L ih => exact Rat.add_nonneg (cap_nonneg s c hs) ih

theorem moment_bound {T : Experiment} {L : List Nat} (hT : T.Valid L)
    (s : Rat) (hs : 0≤s) (small : ∀ c∈L, (c:Rat)*s≤1/2) :
    T.moment (1+s) ≤ expense s L := by
  induction hT with
  | stop => exact Rat.le_refl
  | @flip c L p a b A B p0 p1 ac bc center _ _ ihA ihB =>
    have q0 : 0<1+s := by grind
    have l0 := Rat.le_of_lt (Rat.zpow_pos (n := a) q0)
    have r0 := Rat.le_of_lt (Rat.zpow_pos (n := b) q0)
    have e0 := Rat.le_of_lt (expense_pos s L hs)
    have p0' := (Rat.le_iff_sub_nonneg _ _).mp p1
    have csm := small c (by simp)
    have small' x hx := small x (List.mem_cons_of_mem c hx)
    have la := int_power_upper a c hs ac csm
    have rb := int_power_upper b c hs bc csm
    have lbound := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (ihA small') l0)
      (Rat.mul_le_mul_of_nonneg_right la e0)
    have rbound := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (ihB small') r0)
      (Rat.mul_le_mul_of_nonneg_right rb e0)
    have bv := Coins.rat_add_le (Rat.mul_le_mul_of_nonneg_left lbound p0')
      (Rat.mul_le_mul_of_nonneg_left rbound p0)
    change (1-p)*((1+s)^a*A.moment (1+s)) + p*((1+s)^b*B.moment (1+s)) ≤
      (1+cap s c)*expense s L
    change _ ≤ (1-p)*((1+(a:Rat)*s+cap s c)*expense s L) +
      p*((1+(b:Rat)*s+cap s c)*expense s L) at bv
    have e : (1-p)*((1+(a:Rat)*s+cap s c)*expense s L) +
        p*((1+(b:Rat)*s+cap s c)*expense s L) = (1+cap s c)*expense s L := by grind
    rwa [e] at bv

theorem expense_times_slack (s : Rat) (L : List Nat) (hs : 0≤s)
    (small : varianceBudget s L ≤ 1) : (1-varianceBudget s L)*expense s L ≤ 1 := by
  induction L with
  | nil =>
    change ((1:Rat)-0)*1≤1
    grind
  | cons c L ih =>
    change cap s c+varianceBudget s L≤1 at small
    have h1 := cap_nonneg s c hs
    have h2 := budget_nonneg s L hs
    have hh : varianceBudget s L≤1 := by grind
    have hs' := Rat.mul_nonneg h1 (Rat.add_nonneg h1 h2)
    have e : (1-(cap s c+varianceBudget s L))*(1+cap s c) ≤ 1-varianceBudget s L := by grind
    have tail := ih hh
    change (1-(cap s c+varianceBudget s L))*((1+cap s c)*expense s L) ≤ 1
    rw [← Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (expense_pos s L hs))) tail

theorem expense_le_two (s : Rat) (L : List Nat) (hs : 0≤s) (h : varianceBudget s L≤1/2) :
    expense s L≤2 := by
  have z : varianceBudget s L≤1 := by grind
  have e := expense_times_slack s L hs z
  have h' : 1/2≤1-varianceBudget s L := by grind
  have k := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt (expense_pos s L hs))
  grind

theorem int_power_mono (s : Rat) (hs : 0≤s) {a b : Int} (h : a≤b) :
    (1+s)^a≤(1+s)^b := by
  let d := (b-a).toNat
  have hd : b=a+(d:Int) := by
    dsimp [d]
    omega
  have q0 : 0<(1+s : Rat) := by grind
  have p := Rat.zpow_pos (n := a) q0
  have f := power_lower d hs
  have u := nat_mul_nonneg d hs
  have f' : 1≤(1+s)^d := by grind
  have e := Rat.mul_le_mul_of_nonneg_left f' (Rat.le_of_lt p)
  rw [hd,Rat.zpow_add (Rat.ne_of_gt q0),Rat.zpow_natCast]
  simpa only [Rat.mul_one] using e

/-- A real-free finite concentration bound, valid also for adaptive biased
bits. Choosing a scale with bounded aggregate variance makes the numerator
at most two; the denominator can be bounded by elementary powers. -/
theorem tail_bound {T : Experiment} {L : List Nat} (hT : T.Valid L)
    (s : Rat) (hs : 0≤s) (small : ∀ c∈L, (c:Rat)*s≤1/2)
    (variance : varianceBudget s L≤1/2) (t : Int) :
    (1+s)^t*T.mean (fun x => Coins.indicator (decide (t≤x))) ≤ 2 := by
  have q0 : 0<(1+s : Rat) := by grind
  rw [← Experiment.mean_scale]
  have hf (x : Int) : (1+s)^t*Coins.indicator (decide (t≤x)) ≤ (1+s)^x := by
    by_cases hx : t≤x
    · simpa [Coins.indicator,hx] using int_power_mono s hs hx
    · simp only [Coins.indicator,decide_eq_true_eq,ite_eq_right hx,Rat.mul_zero]
      exact Rat.le_of_lt (Rat.zpow_pos q0)
  have e := Experiment.mean_mono hT _ _ hf
  rw [← Experiment.moment_is_mean (1+s) (Rat.ne_of_gt q0)] at e
  exact Rat.le_trans e (Rat.le_trans (moment_bound hT s hs small) (expense_le_two s L hs variance))

end BHPT.Martingale
