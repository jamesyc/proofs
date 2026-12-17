module
public import BHPT.NibbleTestScore

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat}

def hasSite (t : List (Factor v m)) (x : Fin v) : Bool :=
  t.any fun f => decide (f.site=x)

def meetsSites (t : List (Factor v m)) (Y : List (Fin v)) : Bool :=
  Y.any (hasSite t)

theorem affected_tests_count (T : ProductTest v m) (Y : List (Fin v)) (D : Nat)
    (incidence : ∀ x∈Y, count T (fun t => hasSite t x)≤D) :
    count T (fun t => meetsSites t Y)≤Y.length*D := by
  induction Y with
  | nil => simp [count,meetsSites]
  | cons x Y ih =>
    have hx := incidence x (List.mem_cons_self ..)
    have hy := ih (fun z hz => incidence z (List.mem_cons_of_mem x hz))
    have h := count_or_le T (fun t => hasSite t x) (fun t => meetsSites t Y)
    change count T (fun t => hasSite t x || meetsSites t Y)≤(Y.length+1)*D
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem Box.weaken {a A B : Rat} (h : Box a A) (le : A≤B) : Box a B :=
  ⟨by have e := h.1; grind,Rat.le_trans h.2 le⟩

theorem power_exp_growth {C : Rat} (c1 : 1≤C) {a b : Nat} (h : a≤b) : C^a≤C^b := by
  have s0 : 0≤C-1 := by grind
  have cast : (a:Int)≤(b:Int) := Int.ofNat_le.mpr h
  have q := Martingale.int_power_mono (C-1) s0 cast
  have e : 1+(C-1)=C := by grind
  rw [e,Rat.zpow_natCast,Rat.zpow_natCast] at q
  exact q

end BHPT.Nibble
