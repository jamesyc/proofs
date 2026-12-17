module
public import BHPT.PathChestMix

@[expose] public section

/-! On the complete rectangle any two signed margins of equal
total have a solution uniformly bounded by three times their
normalized size. This solution is rational even for negative
requested entries. -/

namespace BHPT.PathCase.Engine.Linear
variable {α β : Type} {L : List α} {M : List β}
  {r : α → Rat} {c : β → Rat} {e : Rat}

structure Margins (L : List α) (M : List β) (r : α → Rat) (c : β → Rat)
    (f : α → β → Rat) : Prop where
  rows : ∀ x ∈ L, total M (f x) = r x
  cols : ∀ y ∈ M, total L (fun x => f x y) = c y

structure Demand (L : List α) (M : List β) (r : α → Rat) (c : β → Rat)
    (e : Rat) : Prop where
  balanced : total L r = total M c
  rows : ∀ x ∈ L, Small (mass M * e) (r x)
  cols : ∀ y ∈ M, Small (mass L * e) (c y)

def baseFlow (L : List α) (M : List β) (r : α → Rat) (c : β → Rat)
    (x : α) (y : β) : Rat :=
  r x / mass M + c y / mass L - total L r / (mass L * mass M)

theorem times_cancel {x y z : Rat} (nz : z ≠ 0) (h : x*z = y*z) : x = y := by
  have e := congrArg (fun t => t/z) h
  change x*z/z = y*z/z at e
  rw [Rat.mul_div_cancel nz,Rat.mul_div_cancel nz] at e
  exact e

theorem baseFlow.margins (p : Demand L M r c e)
    (l : 0 < mass L) (m : 0 < mass M) :
    Margins L M r c (baseFlow L M r c) := by
  have t := Rat.ne_of_gt (Rat.mul_pos l m)
  have a : mass M * (total L r / (mass L*mass M)) = total L r / mass L := by
    apply times_cancel (Rat.ne_of_gt l)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt l),Rat.mul_comm (mass M),
      Rat.mul_assoc,Rat.mul_comm (mass M),Rat.div_mul_cancel t]
  have b : mass L * (total L r / (mass L*mass M)) = total L r / mass M := by
    apply times_cancel (Rat.ne_of_gt m)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt m),Rat.mul_comm (mass L),
      Rat.mul_assoc,Rat.div_mul_cancel t]
  constructor
  · intro x _
    unfold baseFlow
    rw [sub_total,add_total,constant,anchored M m,total_div,constant,a,←p.balanced]
    grind
  · intro y _
    unfold baseFlow
    rw [sub_total,add_total,total_div,constant,anchored L l,constant,b]
    grind

theorem baseFlow.bound (p : Demand L M r c e) (l : 0 < mass L) (m : 0 < mass M)
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    Small (3*e) (baseFlow L M r c x y) := by
  have a := (p.rows _ hx).divide m
  have b := (p.cols _ hy).divide l
  have all := total_small p.rows
  rw [←Rat.mul_assoc] at all
  have bound := (a.add b).sub (all.divide (Rat.mul_pos l m))
  rw [show e+e+e = 3*e by grind] at bound
  exact bound

theorem Margins.conservation {f : α → β → Rat}
    (p : Margins L M r c f) : total L r = total M c := by
  calc
    total L r = total L (fun x => total M (f x)) := (total_eq p.rows).symm
    _ = total M (fun y => total L (fun x => f x y)) := swap_total L M f
    _ = total M c := total_eq p.cols

end BHPT.PathCase.Engine.Linear
