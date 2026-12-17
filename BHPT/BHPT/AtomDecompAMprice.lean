module
public import BHPT.AtomDecompAMshape

@[expose] public section

/-! Exact costs on single positions and edges, still conditional
on the actual boundary label, including at a marked child. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat} {p : Rat} {m : Flags} {R : List (RevealStep v p)}

theorem cancel {a b c : Rat} (pos : 0<a) (e : a*b=a*c) : b=c := by
  have h := congrArg (a⁻¹*·) e
  rwa [←Rat.mul_assoc,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),
    Rat.one_mul,Rat.one_mul] at h

theorem unchanged (v0 : 0<v) (safe : Safe m R)
    {H : BulkPattern v} (length : H.length=R.length) (kept : erase m H=H) :
    price (changeSteps v0 m R) H=price R H := by
  have e := erased_price v0 safe length
  rw [kept] at e
  exact cancel (Rat.pow_pos (Rat.natCast_pos.mpr v0)) e

theorem one_less (v0 : 0<v) (safe : Safe m R)
    {H G : BulkPattern v} (length : H.length=R.length) (drop : erase m H=G)
    (diff : (pins H).length=(pins G).length+1) :
    price (changeSteps v0 m R) H=(v:Rat)⁻¹*price R G := by
  have vp := Rat.natCast_pos.mpr v0
  have e := erased_price v0 safe length
  rw [drop,diff,Rat.pow_succ,Rat.mul_assoc] at e
  have l := cancel (Rat.pow_pos vp) e
  rw [←l,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt vp),Rat.one_mul]

theorem one_price (v0 : 0<v) (safe : Safe m R)
    (n i : Nat) (y : Fin v) (inside : i<n) (len : n=R.length) :
    price (changeSteps v0 m R) (single n i y)=
      if m i then (v:Rat)⁻¹ else price R (single n i y) := by
  have s := single_size n i y inside
  have e := erase_single m n i y inside
  cases h : m i with
  | false =>
    rw [h,ite_eq_right (by decide)] at e
    exact unchanged v0 safe (s.1.trans len) e
  | true =>
    rw [h,ite_eq_left rfl] at e
    have q := one_less v0 safe (s.1.trans len) e (by rw [s.2,pins_blank];rfl)
    rw [len,free_price,Rat.mul_one] at q
    subst n
    exact q

theorem two_price (v0 : 0<v) (safe : Safe m R)
    (n i j : Nat) (y z : Fin v) (rise : i<j) (inside : j<n) (len : n=R.length)
    (outside : m j=false) :
    price (changeSteps v0 m R) (double n i j y z)=
      if m i then (v:Rat)⁻¹*price R (single n j z) else price R (double n i j y z) := by
  have s := double_size n i j y z rise inside
  have e := erase_double m n i j y z rise inside outside
  cases h : m i with
  | false =>
    rw [h,ite_eq_right (by decide)] at e
    exact unchanged v0 safe (s.1.trans len) e
  | true =>
    rw [h,ite_eq_left rfl] at e
    exact one_less v0 safe (s.1.trans len) e (by rw [s.2,(single_size n j z inside).2];rfl)

end BHPT.AtomPrep.Spur
