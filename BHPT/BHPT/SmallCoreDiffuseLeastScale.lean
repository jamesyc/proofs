module
public import BHPT.SmallCoreDiffuseLeastWalk
public import BHPT.SmallCoreMaskReach

@[expose] public section

/-! Explicit deterministic scales. We can take ε=1/R even on
arbitrarily large scales. The native row deletion and simultaneous
rectangle errors are both much smaller than the witness density. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}

theorem outlier_tenth (big : 1000000≤R) :
    outlierScale R≤precision R/10^18 := by
  have a := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left big 3)
  push_cast at a
  have f : (10:Rat)^18≤(R:Rat)^3 := a
  have Rp : 0<(R:Rat) := Rat.natCast_pos.mpr (by omega)
  have k := Rat.mul_le_mul_of_nonneg_right f (Rat.le_of_lt Rp)
  have fold : (R:Rat)^3*(R:Rat)=(R:Rat)^4 := by grind
  rw [fold] at k
  have p := reciprocal_anti _ _ (Rat.mul_pos (by decide +kernel) Rp) k
  simpa only [outlierScale,precision,Rat.inv_mul_rev,Rat.div_def] using p

theorem rectangle_cost (big : 1000000≤R) :
    maskCost R≤(1:Rat)/2*sigma*witnessDensity (precision R)*precision R := by
  have tiny := outlier_tenth big
  have r := Rat.le_of_lt (outlierScale_pos _ big)
  have non := Rat.le_trans r tiny
  have a := Rat.mul_le_mul_of_nonneg_left tiny r
  have k := Rat.mul_le_mul_of_nonneg_right tiny non
  have p := Rat.mul_nonneg (Rat.le_of_lt (precision_pos big)) (Rat.le_of_lt (precision_pos big))
  unfold maskCost sigma witnessDensity
  grind

theorem omission_cost (big : 1000000≤R) (q : Nat) :
    ((q/(1000*R^40):Nat):Rat)≤precision R/10^18*(q:Rat) := by
  have bound := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self q (1000*R^40))
  rw [Rat.natCast_mul] at bound
  have p : (0:Rat)<(R:Rat) := Rat.natCast_pos.mpr (by omega)
  have dp : 0<((1000*R^40:Nat):Rat) := by
    push_cast
    exact Rat.mul_pos (by decide +kernel) (Rat.pow_pos p)
  have cap := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (missed_down _ big) (outlier_tenth big))
    (Rat.natCast_nonneg (a:=q))
  apply Rat.le_trans _ cap
  apply Rat.le_of_mul_le_mul_right _ dp
  rw [Rat.mul_comm _ (q:Rat),Rat.mul_assoc]
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow] at dp bound ⊢
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt dp),Rat.mul_one]

theorem omission_short (big : 1000000≤R) (q : Nat) (pos : 0<q) :
    ((q/(1000*R^40):Nat):Rat)<(1:Rat)/2*sigma*witnessDensity (precision R)*(q:Rat) := by
  have r := omission_cost big q
  have t := Rat.mul_pos (precision_pos big) (Rat.natCast_pos.mpr pos)
  unfold sigma witnessDensity
  grind

theorem micro_large (big : 1000000≤R) (T0 : 0<T) (q : Nat)
    (small : 1000*R^100*T≤q) : 6000≤q := by
  have s := Nat.pow_le_pow_right (show 1≤R by omega) (show 1≤100 by decide)
  rw [Nat.pow_one] at s
  have h := Nat.mul_le_mul_left (1000*R^100) T0
  rw [Nat.mul_one] at h
  omega

structure Fine (ρ : Rat) (b T R d : Nat) : Prop where
  small : ρ≤precision R
  dp : 200000≤d
  room : ∀ j : Fin 21,(44:Rat)≤maskCost R*maskCost R*(cellSize b j:Rat)
  eps : 2904*((d:Rat)⁻¹)≤maskCost R*maskCost R
  micro : ∀ j : Fin 21,1000*R^100*T≤cellSize b j

namespace Bench
variable (W : Bench C T R d)

def localMask (j : Fin 21) (i : Fin b) (x : Fin (cellSize b j)) :=
  W.mask i (location b j x)

theorem few_poor (num : Fine ρ b T R d) (j : Fin 21)
    (Y : List (Fin (cellSize b j))) (yd : Y.Nodup)
    (enough : witnessDensity (precision R)*(cellSize b j:Rat)≤(Y.length:Rat)) :
    ((poorGuests sigma (witnessDensity (precision R)) (W.localMask j) Y).length:Rat)≤
      precision R*(cellSize b j:Rat) := by
  have s := W.stock
  have h := s.large
  have q0 := cell_pos b (by omega) j
  have u : 0<witnessDensity (precision R) :=
    Rat.mul_pos (precision_pos W.stock.big) (by decide +kernel)
  apply few_poor_guests sigma _ (maskCost R) _ _ _ (by decide +kernel)
    u q0 enough (rectangle_cost W.stock.big)
  intro I id
  have x0 : 0≤maskCost R := (mask_costs W.stock.big num.eps).1
  have dp : 0<(d:Rat) := Rat.natCast_pos.mpr (by have a := num.dp; omega)
  have same : (d:Rat)⁻¹*(cellSize b j:Rat)=slack (cellSize b j) d :=
    Rat.mul_comm _ _
  exact (rectangle_from_pair_counts sigma (d:Rat)⁻¹ _ _ _ _ id yd (by decide +kernel)
    (Rat.le_of_lt (Rat.inv_pos.mpr dp)) x0 (cell_balanced b (by omega) j)
    (num.room j) num.eps (fun i => by rw [same]; exact ((W.check j).rows i).1)
    (fun i k ne => by rw [same]; exact (W.check j).pairs i k ne)).1

end Bench
end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
