module
public import BHPT.PathChestUniformCharges

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

/-! Explicit choices. The first inverse precision T is the
product of the working inverse precision t and the reciprocal
vacancy density. This is the key to the repeated use of the fine
inner estimates. -/

namespace Price

def ledger (a : Nat) := 1000*a*a*a
def working (k a : Nat) := precision k (ledger a) + 3*ledger a
def denominator (k a : Nat) := ledger a * working k a
def initial (k a : Nat) := working k a * denominator k a
def reserve (k a : Nat) := (denominator k a : Rat)⁻¹
def cost (k a : Nat) :=
  reserve k a * reserve k a / ((ledger a : Rat)*(2*(a:Rat)))
def size (k a : Nat) :=
  max (ledger a * (denominator k a * denominator k a)) (sweepCut k (cost k a))
def plan (k a : Nat) : Scale :=
  ⟨k,a,max (size k a) (bottomOrder a (initial k a)),
    working k a,ledger a,initial k a,reserve k a,cost k a⟩

variable {a : Nat}

theorem starts (k a : Nat) : precision k (ledger a) ≤ working k a :=
  Nat.le_add_right ..

theorem wp (k a : Nat) : 0 < working k a := (precision_basic (starts k a)).1

theorem working_big (k a : Nat) : 3*ledger a ≤ working k a :=
  Nat.le_add_left ..

theorem ledger_cast (a : Nat) : (ledger a:Rat) = 1000*a*a*a := by
  simp only [ledger,Rat.natCast_mul,Rat.natCast_ofNat]

theorem tariff (pos : 0 < k) (ap : 6 ≤ a) (ak : 12000*k*k*k ≤ a)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ (k:Rat)*p) :
    Tariff k a (ledger a) p := by
  have u := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ a)
  rw [Rat.natCast_ofNat] at u
  have y := Rat.natCast_le_natCast.mpr ak
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at y
  exact ⟨pos,u,y,by rw [ledger_cast];exact Rat.le_refl,hp,thick⟩

theorem denom_pos (k : Nat) (ap : 6 ≤ a) : 0 < denominator k a := by
  have h : 0 < a := by omega
  have f : 0 < ledger a :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h) h) h
  exact Nat.mul_pos f (wp k a)

theorem rp (k : Nat) (ap : 6 ≤ a) : 0 < reserve k a :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (denom_pos k ap))

theorem reserve_mul (k : Nat) (ap : 6 ≤ a) :
    (denominator k a:Rat)*reserve k a = 1 :=
  Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (denom_pos k ap)))

theorem cancel (k : Nat) (ap : 6 ≤ a) :
    (ledger a:Rat)*reserve k a = (working k a:Rat)⁻¹ := by
  have h := reserve_mul k ap
  rw [denominator,Rat.natCast_mul] at h
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr (wp k a))
  calc
    _ = (ledger a:Rat)*reserve k a*((working k a:Rat)*(working k a:Rat)⁻¹) := by
      rw [Rat.mul_inv_cancel _ nz,Rat.mul_one]
    _ = ((ledger a:Rat)*working k a*reserve k a)*(working k a:Rat)⁻¹ := by grind
    _ = _ := by rw [h,Rat.one_mul]

theorem first_inverse (k : Nat) (ap : 6 ≤ a) :
    (initial k a:Rat)⁻¹ = reserve k a*(working k a:Rat)⁻¹ := by
  have v := reserve_mul k ap
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr (wp k a))
  have w := Rat.mul_inv_cancel _ nz
  have x : 0 < (initial k a:Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos (wp k a) (denom_pos k ap))
  apply times_cancel (Rat.ne_of_gt x)
  rw [Rat.mul_comm _ (initial k a:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt x),
    initial,Rat.natCast_mul]
  rw [show reserve k a*(working k a:Rat)⁻¹*((working k a:Rat)*denominator k a) =
    ((working k a:Rat)*(working k a:Rat)⁻¹)*((denominator k a:Rat)*reserve k a) by grind]
  rw [v,w,Rat.one_mul]

end Price

end BHPT.PathCase.Engine.Cascade
