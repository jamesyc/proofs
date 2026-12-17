module
public import BHPT.AtomDecompQsets

@[expose] public section

/-! All-integer generating-function estimate. One block of b
trials at price 1/(2b) costs at most one bit. -/
namespace BHPT.AtomPrep.SmallMenu

theorem rise {r n : Nat} (small : 2*n≤r) :
    (r+1)^n*r ≤ r^n*(r+2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t : (r+2*n)*(r+1)≤r*(r+2*(n+1)) := by
      rw [Nat.mul_add (r+2*n),Nat.mul_one,Nat.mul_comm (r+2*n) r,
        show r+2*(n+1)=r+2*n+2 by omega,Nat.mul_add r _ 2]
      omega
    calc
      _ = (r+1)^n*r*(r+1) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ r^n*(r+2*n)*(r+1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ ≤ r^n*(r*(r+2*(n+1))) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ t
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem block {r n : Nat} (pos : 0<r) (small : 2*n≤r) :
    (r+1)^n≤r^n*2 := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ r^n*(r+2*n) := rise small
    _ ≤ r^n*(2*r) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.mul_assoc ..).symm

theorem blocks (v b : Nat) (bp : 0<b) :
    (2*b+1)^v ≤ (2*b)^v*2^(v/b+1) := by
  have a := Nat.pow_le_pow_left (block (r:=2*b) (n:=b) (by omega) (Nat.le_refl _)) (v/b)
  have q := block (r:=2*b) (n:=v%b) (by omega) (by have := Nat.mod_lt v bp; omega)
  have c := Nat.mul_le_mul a q
  rw [Nat.mul_pow] at c
  have r := Nat.div_add_mod v b
  calc
    _ = ((2*b+1)^b)^(v/b)*(2*b+1)^(v%b) := by rw [←Nat.pow_mul,←Nat.pow_add,r]
    _ ≤ ((2*b)^b)^(v/b)*2^(v/b)*((2*b)^(v%b)*2) := c
    _ = (((2*b)^b)^(v/b)*(2*b)^(v%b))*(2^(v/b)*2) := by ac_rfl
    _ = _ := by rw [←Nat.pow_mul,←Nat.pow_add,r,Nat.pow_succ]

theorem strong (e : Nat) (h : 5≤e) : 2*e+4<2^e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases t : 5≤e
    · have := ih t
      rw [Nat.pow_succ]
      omega
    · have : e=4 := by omega
      subst e
      decide

end BHPT.AtomPrep.SmallMenu
