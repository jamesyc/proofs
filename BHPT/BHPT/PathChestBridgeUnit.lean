module
public import BHPT.PathChestBridgeRoom

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

def stepWidth (w : Rat) (k : Nat) := w / (12000*(k:Rat))
def unit (w : Rat) (k : Nat) := whole (stepWidth w k)

structure Floor (p w r : Rat) (k : Nat) : Prop where
  density : 0 ≤ p ∧ p ≤ 1
  reciprocal : 1 ≤ (k:Rat)*p
  kpos : 0 < k
  error : 0 ≤ r
  tolerance : 1000*(k:Rat)*k*(r+1) ≤ stepWidth w k
  coarse : 200*(k:Rat)*k*k ≤ stepWidth w k

set_option maxHeartbeats 500000 in
theorem scale_window {b k z u : Rat} (kp : 1 ≤ k) (r0 : 0 ≤ r)
    (p : z ≤ u) (q : u ≤ z+1) (sharp : 1000*k*k*(r+1) ≤ z)
    (eq : z*(12000*k)=w) (h : Near b w r) :
    8000*k*u ≤ b ∧ b ≤ 16000*k*u := by
  have k0 : 0 ≤ k := by grind
  have f := Rat.mul_le_mul_of_nonneg_right kp k0
  have t := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ k*k by grind)
    (show 0 ≤ r+1 by grind)
  have nz : 1000*(r+1) ≤ z := by grind
  have s := Rat.mul_le_mul_of_nonneg_right kp (show 0 ≤ z by grind)
  have m := Rat.mul_le_mul_of_nonneg_left (show 1000 ≤ z by grind) k0
  have d := Rat.mul_le_mul_of_nonneg_left p k0
  have e := Rat.mul_le_mul_of_nonneg_left q k0
  rcases h with ⟨l,a⟩
  constructor <;> grind

theorem Floor.step_pos (h : Floor p w r k) : 0 < stepWidth w k := by
  have kp : (0:Rat) < k := Rat.natCast_pos.mpr h.kpos
  have z := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (show (0:Rat) < 200 by decide) kp) kp) kp
  have := h.coarse
  grind

theorem Floor.enough (h : Floor p w r k) (close : Near (n:Rat) w r) :
    Tally p w r k (unit w k) n := by
  have kp : (1:Rat) ≤ k := Rat.natCast_le_natCast.mpr h.kpos
  have z := Rat.mul_pos (show (0:Rat) < 12000 by decide) (Rat.natCast_pos.mpr h.kpos)
  have value : stepWidth w k * (12000*(k:Rat)) = w :=
    Rat.div_mul_cancel (Rat.ne_of_gt z)
  have lo : stepWidth w k ≤ (unit w k : Rat) := ceil_above _
  have hi : (unit w k : Rat) ≤ stepWidth w k + 1 := ceil_below (Rat.le_of_lt h.step_pos)
  have window := scale_window kp h.error lo hi h.tolerance value close
  have pos : 0 ≤ w := value ▸ Rat.le_of_lt (Rat.mul_pos h.step_pos z)
  exact ⟨h.density,h.reciprocal,h.kpos,h.error,pos,close,window.1,window.2,
    Rat.le_trans h.tolerance lo,Rat.le_trans h.coarse lo⟩

theorem Floor.pos (h : Floor p w r k) : 0 < unit w k :=
  Rat.natCast_pos.mp (by have l := h.step_pos;have u := ceil_above (stepWidth w k);unfold unit;grind)

theorem Floor.room (h : Floor p w r k) (q : Stats M L K p w r) :
    Rect.Conditions M L K (unit w k) := q.room (h.enough q.size)

end BHPT.PathCase.Engine.Clear
