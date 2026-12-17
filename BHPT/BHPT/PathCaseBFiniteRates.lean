module
public import BHPT.PathCaseBQueries
public import BHPT.PathCOddQuota

@[expose] public section

/-! Explicit rate-to-stock arithmetic. The odd-route margins can be
paid by rational per-vertex rates; there is no additional "large N"
filter hidden below these interfaces. -/
namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble

theorem rate_to_nat_stock (N count d : Nat) (d0 : 0<d)
    (b : (N:Rat)*(d:Rat)⁻¹≤(count:Rat)) : N≤d*count := by
  have pd : (0:Rat)<(d:Rat) := Rat.natCast_pos.mpr d0
  have h := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt pd)
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pd),Rat.mul_one,Rat.mul_comm (count:Rat)] at h
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using h)

theorem stock_to_room (N count d : Nat) (d0 : 0<d) (large : (400*d)^2≤N)
    (b : (N:Rat)*(d:Rat)⁻¹≤(count:Rat)) :
    100*CPrecharge.oddRadius N<count :=
  CPrecharge.odd_density_margin d0 large (rate_to_nat_stock N count d d0 b)

theorem bond_absolute (n count debit : Nat) (forecast center ε e : Rat)
    (near : Box (forecast-center) e)
    (read : (forecast-ε)*(n:Rat)-(debit:Rat)≤(count:Rat) ∧
      (count:Rat)≤(forecast+ε)*(n:Rat)+(debit:Rat)) :
    Box ((count:Rat)-center*(n:Rat)) ((e+ε)*(n:Rat)+(debit:Rat)) := by
  have n0 : 0≤(n:Rat) := Rat.natCast_nonneg
  have lo := Rat.mul_le_mul_of_nonneg_right near.1 n0
  have hi := Rat.mul_le_mul_of_nonneg_right near.2 n0
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul] at lo hi read
  have a := read.1
  have b := read.2
  constructor <;> simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_add] <;> grind

/-- Lower and upper Hall-window readout from one fixed normalized
rate, with the explicit raw-to-target and finite edit debits. -/
theorem bond_relative (n count debit : Nat) (forecast center ε e γ : Rat)
    (near : Box (forecast-center) e)
    (read : (forecast-ε)*(n:Rat)-(debit:Rat)≤(count:Rat) ∧
      (count:Rat)≤(forecast+ε)*(n:Rat)+(debit:Rat))
    (price : (e+ε)*(n:Rat)+(debit:Rat)≤2*γ*(center*(n:Rat))) :
    (1-2*γ)*(center*(n:Rat))≤(count:Rat) ∧
    (count:Rat)≤(1+2*γ)*(center*(n:Rat)) := by
  have gap := (bond_absolute n count debit forecast center ε e near read).weaken price
  have l := gap.1
  have u := gap.2
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.one_mul] at l u ⊢
  constructor <;> grind

/-- The same calculation for a coarse lower density: the rational
floor is converted to the actual natural counted stock. -/
theorem bond_stock (n count debit d : Nat) (forecast ε : Rat) (d0 : 0<d)
    (read : (forecast-ε)*(n:Rat)-(debit:Rat)≤(count:Rat))
    (price : (n:Rat)*(d:Rat)⁻¹≤(forecast-ε)*(n:Rat)-(debit:Rat)) :
    n≤d*count :=
  rate_to_nat_stock n count d d0 (Rat.le_trans price read)
end BHPT.PathCase
