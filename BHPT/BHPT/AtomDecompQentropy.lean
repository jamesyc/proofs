module
public import BHPT.AtomDecompQscale

@[expose] public section

/-! The exact sublist polynomial and a dyadic entropy cost valid for
all finite v,k,d; no asymptotic Big-O or unstated real logarithm. -/
namespace BHPT.AtomPrep.SmallMenu
variable {α : Type}

theorem scale (U : List α) (f : α→Nat) (m : Nat) :
    (U.map fun x => f x*m).sum=(U.map f).sum*m := by
  induction U with
  | nil => simp
  | cons a U ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.add_mul]

theorem polynomial (U : List α) (r : Nat) :
    ((choose U).map (fun Y => r^(U.length-Y.length))).sum = (r+1)^U.length := by
  induction U with
  | nil => simp [choose]
  | cons a U ih =>
    have up : ((choose U).map (fun Y => r^((a::U).length-Y.length))).sum =
        ((choose U).map (fun Y => r^(U.length-Y.length))).sum*r := by
      rw [←scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro Y m
      have b := ((chosen ..).mp m).length_le
      have e : (a::U).length-Y.length=U.length-Y.length+1 := by rw [List.length_cons]; omega
      rw [e,Nat.pow_succ]
    rw [choose,List.map_append,List.sum_append,up,List.map_map]
    simp only [Function.comp_def,List.length_cons,Nat.add_sub_add_right,ih]
    rw [Nat.pow_succ,Nat.mul_add _ r 1,Nat.mul_one]

theorem filtered (U : List α) (p : α→Bool) (f : α→Nat) (cost : Nat)
    (h : ∀ a,p a=true→cost≤f a) :
    (U.filter p).length*cost ≤ (U.map f).sum := by
  induction U with
  | nil => simp
  | cons a U ih =>
    cases m : p a
    · simpa only [List.filter_cons,m,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
        using Nat.le_trans ih (Nat.le_add_left _ (f a))
    · have t := Nat.add_le_add ih (h _ m)
      rw [Nat.add_comm (U.map f).sum] at t
      simpa only [List.filter_cons,m,ite_true,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
        using t

theorem scaled (v k r : Nat) (pos : 0<r) :
    (hosts v k).length*r^v ≤ (r+1)^v*r^k := by
  have h := filtered (choose (List.finRange v)) (fun Y => decide (Y.length≤k))
    (fun Y => r^((List.finRange v).length-Y.length)*r^k) (r^v) (by
      intro a m
      rw [←Nat.pow_add,List.length_finRange]
      have b : a.length≤k := of_decide_eq_true m
      exact Nat.pow_le_pow_right pos (by omega))
  rw [scale,polynomial,List.length_finRange] at h
  exact h

theorem entropy (v k d : Nat) :
    (hosts v k).length≤2^((d+1)*k+v/2^d+1) := by
  let b := 2^d
  have bp : 0<b := Nat.pow_pos (by decide)
  have r : 2*b=2^(d+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<2*b) : 0<(2*b)^v)
  calc
    _ ≤ (2*b+1)^v*(2*b)^k := scaled v k (2*b) (by omega)
    _ ≤ (2*b)^v*2^(v/b+1)*(2*b)^k := Nat.mul_le_mul_right _ (blocks v b bp)
    _ = (2*b)^k*2^(v/b+1)*(2*b)^v := by ac_rfl
    _ = _ := by rw [r,←Nat.pow_mul,←Nat.pow_add,←Nat.add_assoc]

end BHPT.AtomPrep.SmallMenu
