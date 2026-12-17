module
public import BHPT.PathChestCorners

@[expose] public section

/-! Actual four-cycle support, as opposed to a formal transfer
on the complete grid. Only the two lists quantify active sites. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β : Type} {L : List α} {M : List β}
  {G : α → β → Bool} {d f : Rat} {P Q : Allocation α β}

theorem spread_sub (x y z : Rat) : x*(y-z) = x*y - x*z := by grind
theorem spread_sub' (x y z : Rat) : (x-y)*z = x*z-y*z := by grind
theorem zero_ratio (x : Rat) : 0/x = 0 := by rw [Rat.div_def,Rat.zero_mul]
theorem sub_nil (x : Rat) : x-0 = x := by grind

structure Square (G : α → β → Bool) (x : α) (y : β) (a : α) (b : β) : Prop where
  xy : G x y
  xb : G x b
  ay : G a y
  ab : G a b

theorem Square.swapX {x a : α} {y b : β} (p : Square G x y a b) :
    Square G a y x b := ⟨p.ay,p.ab,p.xy,p.xb⟩

theorem Square.swapY {x a : α} {y b : β} (p : Square G x y a b) :
    Square G x b a y := ⟨p.xb,p.xy,p.ab,p.ay⟩

structure Squares (L : List α) (M : List β) (G : α → β → Bool)
    (d : Rat) (P : Allocation α β) : Prop where
  bound : ∀ x ∈ L, ∀ y ∈ M, ∀ a ∈ L, ∀ b ∈ M,
    Small d (mass L*mass M*P x y a b)
  fits : ∀ x ∈ L, ∀ y ∈ M, ∀ a ∈ L, ∀ b ∈ M, ¬Square G x y a b →
    P x y a b = 0

def together (P Q : Allocation α β) : Allocation α β :=
  fun x y a b => P x y a b + Q x y a b

theorem shadow_together (L : List α) (M : List β) (P Q : Allocation α β)
    (x : α) (y : β) :
    shadow L M (together P Q) x y = shadow L M P x y + shadow L M Q x y := by
  have eq (a : α) (b : β) :
      corner (together P Q) x y a b = corner P x y a b + corner Q x y a b := by
    unfold corner wedge together;grind
  simp only [shadow,eq,add_total]

namespace Squares
variable (p : Squares L M G d P)
include p

theorem add (q : Squares L M G f Q) : Squares L M G (d+f) (together P Q) := by
  constructor
  · intro x hx y hy a ha b hb
    rw [together,Rat.mul_add]
    exact (p.bound x hx y hy a ha b hb).add (q.bound x hx y hy a ha b hb)
  · intro x hx y hy a ha b hb bad
    rw [together,p.fits x hx y hy a ha b hb bad,
      q.fits x hx y hy a ha b hb bad,Rat.zero_add]

theorem wedge_bound (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (a : α) (ha : a ∈ L) (b : β) (hb : b ∈ M) :
    Small (2*d) (mass L * mass M * wedge P x y a b) := by
  rw [wedge,spread_sub,show 2*d = d+d by grind]
  exact (p.bound x hx y hy a ha b hb).sub (p.bound x hx b hb a ha y hy)

theorem corner_bound (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (a : α) (ha : a ∈ L) (b : β) (hb : b ∈ M) :
    Small (4*d) (mass L * mass M * corner P x y a b) := by
  rw [corner,spread_sub,show 4*d = 2*d+2*d by grind]
  exact (p.wedge_bound x hx y hy a ha b hb).sub (p.wedge_bound a ha y hy x hx b hb)

theorem wedge_zero (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (a : α) (ha : a ∈ L) (b : β) (hb : b ∈ M) (bad : ¬Square G x y a b) :
    wedge P x y a b = 0 := by
  rw [wedge,p.fits x hx y hy a ha b hb bad,
    p.fits x hx b hb a ha y hy (fun s => bad s.swapY),Rat.sub_self]

theorem corner_zero (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (a : α) (ha : a ∈ L) (b : β) (hb : b ∈ M) (bad : ¬Square G x y a b) :
    corner P x y a b = 0 := by
  rw [corner,p.wedge_zero x hx y hy a ha b hb bad,
    p.wedge_zero a ha y hy x hx b hb (fun s => bad s.swapX),Rat.sub_self]

theorem moved_bound (lp : 0 < mass L) (mp : 0 < mass M)
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    Small (2*d) (moved L M P x y) :=
  small_box lp mp (fun a ha b hb => p.wedge_bound a ha y hy x hx b hb)

theorem moved_zero (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (bad : G x y ≠ true) : moved L M P x y = 0 :=
  total_zero fun a ha => total_zero fun b hb =>
    p.wedge_zero a ha y hy x hx b hb (fun s => bad s.ay)

end Squares
end BHPT.PathCase.Engine.Linear
