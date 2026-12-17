module
public import BHPT.PathChestPivot

@[expose] public section

/-! Unwind the second transfer. Because its current column is the
pivot, the kernel is independent of the old row. This is the
identity that cancels all interference between different rows. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β : Type} {L : List α} {M : List β}
  {G : α → β → Bool} {u e : Rat} {P : β → α → β → Rat}

def reflectBack (L : List α) (M : List β) (G : α → β → Bool)
    (P : β → α → β → Rat) : Allocation α β :=
  fun x y a t => (P t x y*pick L G y y t a)/mass M

namespace Joint
variable (p : Joint L M G u)
include p

theorem back_squares (q : ∀ t ∈ M, Kernel L M G e (P t))
    (ready : ∀ t ∈ M, ∀ x ∈ L, ∀ y ∈ M, G x t ≠ true → P t x y = 0) :
    Squares L M G (e*u) (reflectBack L M G P) := by
  constructor
  · intro x hx y hy a ha t ht
    rw [reflectBack,Rat.mul_assoc (mass L),anchored M p.right]
    exact (p.common y hy y hy t ht).bound _ ha ((q t ht).bound x hx y hy)
  · intro x hx y hy a ha t ht bad
    unfold reflectBack
    by_cases xy : G x y = true
    · by_cases xt : G x t = true
      · have off : triple G y y t a ≠ true := by
          intro h
          simp only [triple,Bool.and_eq_true_iff] at h
          exact bad ⟨xy,xt,h.1.1,h.2⟩
        rw [(p.common y hy y hy t ht).fits _ ha off,Rat.mul_zero,zero_ratio]
      · rw [ready t ht _ hx _ hy xt,Rat.zero_mul,zero_ratio]
    · rw [(q t ht).fits _ hx _ hy xy,Rat.zero_mul,zero_ratio]

theorem back_first (q : ∀ t ∈ M, Kernel L M G e (P t))
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    direct L M (reflectBack L M G P) x y = mean M (fun t => P t x y) := by
  rw [direct,swap_total L M (fun a t => wedge (reflectBack L M G P) x y a t)]
  have h (t : β) (ht : t ∈ M) :
      total L (fun a => wedge (reflectBack L M G P) x y a t) =
      P t x y/mass M - P y x t/mass M := by
    simp only [wedge,reflectBack,sub_total,total_div]
    rw [(p.common y hy y hy t ht).mean,(p.common t ht t ht y hy).mean]
  rw [total_eq h,sub_total,total_div,total_div,(q y hy).exact.rows _ hx,
    zero_ratio,sub_nil,mean]

omit p in
theorem back_last (q : ∀ t ∈ M, Kernel L M G e (P t))
    (x : α) (y : β) (hy : y ∈ M) :
    moved L M (reflectBack L M G P) x y = 0 := by
  rw [moved,swap_total L M (fun a t => wedge (reflectBack L M G P) a y x t)]
  apply total_zero
  intro t ht
  simp only [wedge,reflectBack,sub_total,total_div,total_mul]
  rw [(q t ht).exact.cols y hy,(q y hy).exact.cols t ht,Rat.zero_mul,
    Rat.zero_mul,Rat.sub_self]

theorem back_shadow (q : ∀ t ∈ M, Kernel L M G e (P t))
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    shadow L M (reflectBack L M G P) x y = mean M (fun t => P t x y) := by
  rw [shadow_eq,p.back_first q x hx y hy,back_last q x y hy,sub_nil]

end Joint
end BHPT.PathCase.Engine.Linear
