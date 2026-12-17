module
public import BHPT.SmallCorePostSampleLayout

@[expose] public section

/-! Compute the two tiny-mode row denominators from actual label
losses, never from an assumed distribution of legal positions. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide MaskCoins.GlobalPools
open MaskCoins.GlobalPools.CyclicCells PaperPressure LoadCaps
open Chronology (Ledger Task ready options)
variable {F : Family b} {r : Nat}

def outlierScale (R : Nat) : Rat := ((R:Rat)^4)⁻¹

theorem core_loss_tiny (R q : Nat) (large : 1000000≤R) :
    (2:Rat)*(q/(1000*R^40):Nat)≤outlierScale R*(q:Rat) := by
  have D0 : 0<1000*R^40 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have P0 : 0<R^4 := Nat.pow_pos (by omega)
  have Q0 : (0:Rat)<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr (by omega : 0<R))
  have v := nat_div_le_rational q (1000*R^40) D0
  have b := Rat.mul_le_mul_of_nonneg_left v (by decide : (0:Rat)≤2)
  have p := Nat.pow_le_pow_right (show 1≤R by omega) (show 4≤40 by decide)
  have scale : 2*R^4≤1000*R^40 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 p) (Nat.mul_le_mul_right (R^40) (by decide : 2≤1000))
  have rscale := Rat.natCast_le_natCast.mpr scale
  push_cast at rscale
  have D := Rat.natCast_pos.mpr D0
  have d1 : 0<(1000*R^40:Nat) := D0
  have ee : ((q:Rat)/(1000*R^40:Nat))*(1000*R^40:Nat)=(q:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt D)
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt Q0)
  have mul := Rat.mul_le_mul_of_nonneg_right rscale (Rat.natCast_nonneg (a:=q))
  apply Rat.le_trans b
  apply Rat.le_of_mul_le_mul_right _ D
  apply Rat.le_of_mul_le_mul_right _ Q0
  unfold outlierScale
  push_cast at ee ⊢
  grind

theorem core_loss_coarse (R q : Nat) (large : 1000000≤R) :
    (q/(1000*R^40):Nat)≤(1:Rat)/1000*sigma*(q:Rat) := by
  have D0 : 0<1000*R^40 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have v := nat_div_le_rational q (1000*R^40) D0
  have pow : 1000≤R^40 := Nat.le_trans (by omega : 1000≤R)
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 1≤R by omega) (show 1≤40 by decide))
  have big : 1000000≤1000*R^40 := Nat.mul_le_mul_left 1000 pow
  have size := Rat.natCast_le_natCast.mpr big
  have coef : 0≤(1:Rat)/1000*sigma*(q:Rat) := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide +kernel) sigma_unit.1) Rat.natCast_nonneg
  have col := Rat.mul_le_mul_of_nonneg_left size coef
  apply Rat.le_trans v
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr D0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr D0))]
  unfold sigma at *
  grind

structure Pressure (S : Ledger F r) (t : Task F 21 r) (mode : Mode b) (R U : Nat) : Prop where
  stock : 1000*R^100*U≤cellSize b t.read.pool
  guest : ∀ j,(S.block.occupied j).length≤U
  resident : ∀ x,(S.block.usersOf x).length≤K R*U
  owners : ∀ O,mode=.owners O→(∀ j,(ownedBy O j).length≤2000) ∧ ∀ x,(O x).length≤8
  history : (S.block.predecessorNames t.read.guest t.original).length≤2001+2*R^2
  degree : ∀ y,S.block.used.degree y≤K R*U

theorem actual_losses (large : 462≤b) (mask : Fin b→Fin b→Bool) (mode : Mode b)
    (S : Ledger F r) (t : Task F 21 r) (R U : Nat) (big : 1000000≤R)
    (press : Pressure S t mode R U) :
    (t.base (postLayout b large mask)).length≤(options (postLayout b large mask) mode S t).length+
      cellSize b t.read.pool/(1000*R^40)+(guard S.usage t.active t.cap).length :=
  S.block.paper_side_offer _ _ mode _ _ (t.base_nodup _) R U _ big press.stock
    press.guest press.resident press.owners press.history press.degree

theorem base_mask_floor (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (t : Task F 21 r) (E : Rat) (checked : (pool b large W t.read.pool).Checked sigma E mask)
    (err : E≤(1:Rat)/200*sigma*(cellSize b t.read.pool:Rat)) :
    (199:Rat)/200*sigma*(cellSize b t.read.pool:Rat)≤((t.base (postLayout b large mask)).length:Rat) := by
  rw [base_count large mask W t]
  have h := (checked.rows t.read.guest).1
  change sigma*(cellSize b t.read.pool:Rat)-E≤_ at h
  grind

theorem guarded_ready (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (mode : Mode b) (S : Ledger F r) (t : Task F 21 r) (R U : Nat) (big : 1000000≤R)
    (press : Pressure S t mode R U) (fresh : t.original∉S.block.live t.read.guest)
    (E : Rat) (checked : (pool b large W t.read.pool).Checked sigma E mask)
    (err : E≤(1:Rat)/200*sigma*(cellSize b t.read.pool:Rat))
    (extra : ((guard S.usage t.active t.cap).length:Rat)≤(4:Rat)/100*sigma*(cellSize b t.read.pool:Rat)) :
    ready (postLayout b large mask) mode S t := by
  refine ⟨fresh,post_fits large mask t.read.pool _ ?_⟩
  have g := actual_losses large mask mode S t R U big press
  have casts := Rat.natCast_le_natCast.mpr g
  push_cast at casts
  have m := base_mask_floor large mask W t E checked err
  have fee := core_loss_coarse R (cellSize b t.read.pool) big
  have sz := Rat.mul_nonneg sigma_unit.1 (Rat.natCast_nonneg (a:=cellSize b t.read.pool))
  grind

theorem positive_row_budgets (A : TiltFamily b) (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (W : Fin 21→WeightBook b) (mode : Mode b) (S : Ledger F r) (t : Task F 21 r)
    (R U : Nat) (big : 1000000≤R) (press : Pressure S t mode R U)
    (noExtra : t.active=[]) (E : Rat) (checked : (pool b large W t.read.pool).Checked sigma E mask)
    (err : E≤(1:Rat)/200*sigma*(cellSize b t.read.pool:Rat)) :
    (95:Rat)/100*sigma*(cellSize b t.read.pool:Rat)≤rowMass (options (postLayout b large mask) mode S t) A.weight ∧
    (A.goodFlag large W mask (outlierScale R) t.read.pool t.read.guest=true→
      (sigma-2*outlierScale R)*(cellSize b t.read.pool:Rat)≤
        rowMass (options (postLayout b large mask) mode S t) A.weight ∧
      rowMass (options (postLayout b large mask) mode S t) A.weight≤
        (sigma+2*outlierScale R)*(cellSize b t.read.pool:Rat)) := by
  have h := actual_losses large mask mode S t R U big press
  rw [noExtra] at h
  change (t.base (postLayout b large mask)).length≤_+cellSize b t.read.pool/(1000*R^40)+0 at h
  rw [Nat.add_zero] at h
  apply native_plate_bounds A large mask W mode S t (outlierScale R) _ h
    (core_loss_tiny R (cellSize b t.read.pool) big)
  have m := base_mask_floor large mask W t E checked err
  have fee := core_loss_coarse R (cellSize b t.read.pool) big
  have c := Rat.natCast_le_natCast.mpr h
  push_cast at c
  have sz := Rat.mul_nonneg sigma_unit.1 (Rat.natCast_nonneg (a:=cellSize b t.read.pool))
  grind

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
