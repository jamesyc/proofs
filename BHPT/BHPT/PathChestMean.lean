module
public import BHPT.PathChestSquares

@[expose] public section

/-! Averaging first transfers over all possible return columns
will make the last return simultaneous and sparse. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β γ : Type} {L : List α} {M : List β} {N : List γ}
  {G : α → β → Bool} {d : Rat} {P : γ → Allocation α β}

def mean (N : List γ) (f : γ → Rat) := total N f / mass N

theorem mean_eq {f g : γ → Rat} (h : ∀ z ∈ N, f z = g z) :
    mean N f = mean N g := by rw [mean,mean,total_eq h]

theorem mean_zero {f : γ → Rat} (h : ∀ z ∈ N, f z = 0) :
    mean N f = 0 := by rw [mean,total_zero h,zero_ratio]

theorem mean_const (np : 0 < mass N) (d : Rat) :
    mean N (fun _ => d) = d := by
  rw [mean,constant,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt np)]

theorem mean_sub (N : List γ) (f g : γ → Rat) :
    mean N (fun z => f z - g z) = mean N f - mean N g := by
  simp only [mean,sub_total,Rat.div_def,spread_sub']

theorem mean_mul (N : List γ) (u : Rat) (f : γ → Rat) :
    mean N (fun z => u*f z) = u*mean N f := by
  simp only [mean,mul_total,Rat.div_def,Rat.mul_assoc]

theorem mean_sum (L : List α) (N : List γ) (f : α → γ → Rat) :
    total L (fun x => mean N (f x)) =
      mean N (fun z => total L (fun x => f x z)) := by
  simp only [mean,total_div]
  rw [swap_total L N f]

def average (N : List γ) (P : γ → Allocation α β) : Allocation α β :=
  fun x y a b => mean N (fun z => P z x y a b)

theorem mean_squares (np : 0 < mass N) (p : ∀ z ∈ N, Squares L M G d (P z)) :
    Squares L M G d (average N P) := by
  constructor
  · intro x hx y hy a ha b hb
    rw [average,←mean_mul]
    exact (total_small (fun z hz => (p z hz).bound x hx y hy a ha b hb)).divide np
  · intro x hx y hy a ha b hb bad
    exact mean_zero (fun z hz => (p z hz).fits x hx y hy a ha b hb bad)

theorem shadow_average (L : List α) (M : List β) (N : List γ)
    (P : γ → Allocation α β) (x : α) (y : β) :
    shadow L M (average N P) x y = mean N (fun z => shadow L M (P z) x y) := by
  simp only [shadow,corner,wedge,average,←mean_sub,mean_sum]

end BHPT.PathCase.Engine.Linear
