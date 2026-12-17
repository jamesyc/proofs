module
public import BHPT.PathChestNativeTallies

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {u v w d : Nat}

theorem floor_twice (p : 0 < d) (q : d ≤ n) : n ≤ 2*d*(n/d) := by
  have k := Nat.mod_add_div n d
  have a := Nat.mod_lt n p
  have m := (Nat.le_div_iff_mul_le p).mpr (by rwa [Nat.one_mul] : 1*d ≤ n)
  have f := Nat.mul_le_mul_left d m
  rw [Nat.mul_one] at f
  rw [Nat.mul_assoc];omega

/-- One closed integer specialization. For larger, intermediate
scales, users can instead discharge Native directly. -/
def floorLaunch (u v w : Nat) :=
  max (max u (max v w)) (launch (2*u) (2*v) (2*w))

theorem floor_native
    (hu : 2 ≤ u) (hv : 100*((2*u)*(2*u)) ≤ v) (hw : 3 ≤ w)
    (hd : 6*precisionE (scaleFor (2*u) (2*v) (2*w)) ≤ d)
    (large : floorLaunch u v w ≤ b) :
    Native b (hostOrder b/w) (hostOrder b/v-1) (hostOrder b/d)
      (hostOrder b/u) (2*u) (2*v) (2*w) := by
  have pos : 0 < 2*u := by omega
  have vp := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos pos pos)) hv
  unfold floorLaunch at large
  have ub : u ≤ hostOrder b := by unfold hostOrder;omega
  have vb : v ≤ hostOrder b := by unfold hostOrder;omega
  have wb : w ≤ hostOrder b := by unfold hostOrder;omega
  have enough := (Nat.le_div_iff_mul_le vp).mpr
    (show 1*v ≤ hostOrder b by rw [Nat.one_mul];exact vb)
  have add : hostOrder b/v-1+1=hostOrder b/v := by omega
  refine ⟨floor_twice (by omega) ub,?_,?_,?_,floor_twice (by omega) wb,?_,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hu) (Nat.mul_div_le ..)
  · rw [add]
    exact floor_twice vp vb
  · rw [add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hv) (Nat.mul_div_le ..)
  · have m := Nat.le_trans (Nat.mul_le_mul_right _ hw) (Nat.mul_div_le (hostOrder b) w)
    unfold hostOrder at *
    omega
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hd) (Nat.mul_div_le ..)

end BHPT.PathCase.StageG
