module
public import BHPT.SmallCoreActualSampleTilt

@[expose] public section

/-! The paper's numeric row hypotheses are discharged by the actual
mask, sample-adaptive tilt and physical state ledgers. This is the
full tiny ordinary projection step, conditional only on its original
block stock and recorded resource invariants. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide MaskCoins.GlobalPools
open MaskCoins.GlobalPools.CyclicCells PaperPressure LoadCaps
open Chronology (Ledger Task options)
variable {F : Family b} {r : Nat}

theorem outlierScale_pos (R : Nat) (large : 1000000≤R) : 0<outlierScale R :=
  Rat.inv_pos.mpr (Rat.pow_pos (Rat.natCast_pos.mpr (by omega)))

theorem reciprocal_anti (a b : Rat) (a0 : 0<a) (h : a≤b) : b⁻¹≤a⁻¹ := by
  have b0 : 0<b := by grind
  apply Rat.le_of_mul_le_mul_right _ b0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt b0)]
  have t := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr a0))
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt a0)] at t

theorem outlierScale_small (R : Nat) (large : 1000000≤R) : outlierScale R≤(1:Rat)/10^8 := by
  have v := Nat.pow_le_pow_left (show 100≤R by omega) 4
  have V := Rat.natCast_le_natCast.mpr v
  push_cast at V
  have d : (10:Rat)^8≤(R:Rat)^4 := V
  have q := reciprocal_anti _ _ (by decide +kernel) d
  simpa only [outlierScale,Rat.div_def,Rat.one_mul] using q

theorem missed_down (R : Nat) (large : 1000000≤R) :
    (1:Rat)/(1000*(R:Rat)^40)≤outlierScale R := by
  have v := Nat.pow_le_pow_right (show 1≤R by omega) (show 4≤40 by decide)
  have V := Rat.natCast_le_natCast.mpr v
  push_cast at V
  have p : (0:Rat)<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr (by omega))
  have one := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1000 by decide)
    (Rat.pow_nonneg (n:=40) (Rat.natCast_nonneg (a:=R)))
  rw [Rat.one_mul] at one
  have e := reciprocal_anti _ _ p (Rat.le_trans V one)
  simpa only [outlierScale,Rat.div_def,Rat.one_mul] using e

theorem native_stock (large : 462≤b) (mask : Fin b→Fin b→Bool) (A : TiltFamily b)
    (sites : Fin 4→List (SampleFactorial.Site b 21)) (g : Fin 4) (x : Fin b) (R d : Nat)
    (big : 1000000≤R) (d0 : 0<d)
    (W : Fin 21→WeightBook b)
    (cap : ∀ j g i,SampleFactorial.siteMass (sites g) i j≤2)
    (identity : ∀ j,W j=groupedBook sites j (cap j))
    (checked : ∀ j,(pool b large W j).Checked sigma (slack (cellSize b j) d) mask)
    (room : ∀ j,(44:Rat)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R)*(cellSize b j:Rat))
    (acc : 2904*((d:Rat)⁻¹)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R))
    (err : ∀ j,slack (cellSize b j) d≤outlierScale R*(cellSize b j:Rat))
    (tot : ∀ j,totalWeight (W j) g≤(11:Rat)/10*(cellSize b j:Rat))
    (guest : ∀ j i,SampleFactorial.siteMass (sites g) i j≤(101:Rat)/100) :
    Stock (postLayout b large mask) (sites g) x (A.goodFlag large W mask (outlierScale R)) (outlierScale R) := by
  let P := postLayout b large mask
  let j := label x
  have localQ : poolMass (P:=P) x=(cellSize b j:Rat) := by
    unfold poolMass
    rw [post_pool_exact]
    rfl
  have bad := A.badFlag_count large W mask (outlierScale R) (outlierScale_pos R big)
    j d0 (checked j) (room j) acc
  refine stock_of_checked P sites x g _ _ _ (Rat.le_of_lt (outlierScale_pos R big)) (pool b large W j) (cap j)
    (identity j) (checked j) ?_ ?_ (guest j) ?_
  · rw [localQ]
    exact err j
  · rw [localQ]
    exact tot j
  · rw [localQ]
    exact bad

variable {a : Fin b} {S : Ledger F r} {T : List (Task F 21 r)} {Q : Weighted.Run b T.length}
variable {kind : Task F 21 r→ChoiceKind} {price : Ledger F r→Task F 21 r→Fin b→Rat}

theorem all_native_row_budgets (large : 462≤b) (mask : Fin b→Fin b→Bool) (A : TiltFamily b)
    (W : Fin 21→WeightBook b) (mode : Mode b) (k : Fin r) (scale : Nat)
    (D : Walk (postLayout b large mask) mode a (capStop scale k)
      (choosePolicy (postLayout b large mask) mode kind A.weight A.positive price) S T Q)
    (tr : List (Fin b)) (live : Q.Reached tr) (x : Fin b) (R U d : Nat) (big : 1000000≤R)
    (checked : ∀ j,(pool b large W j).Checked sigma (slack (cellSize b j) d) mask)
    (err : ∀ j,slack (cellSize b j) d≤(1:Rat)/200*sigma*(cellSize b j:Rat))
    (guard : ∀ t∈T,t.read.weight≠0→t.active=[])
    (press : ∀ V∈D.entered tr,Pressure V.base.before V.base.task mode R U) :
    RowBudgets D tr x (A.goodFlag large W mask (outlierScale R)) (outlierScale R) := by
  let P := postLayout b large mask
  let j := P.poolOf x
  have q : poolMass (P:=P) x=(cellSize b j:Rat) := by unfold poolMass; rw [post_pool_exact]
  have atVisit (V : Visits P mode kind A.weight A.positive price) (h : V∈D.entered tr)
      (mass : V.base.task.read.weight≠0) :=
    positive_row_budgets A large mask W mode V.base.before V.base.task R U big (press V h)
      (guard _ (D.actual_task tr live V h) mass) _ (checked V.base.task.read.pool) (err V.base.task.read.pool)
  constructor
  · intro V vh hj hv
    have g := (atVisit V vh hv).1
    change V.base.task.read.pool=j at hj
    rw [q]
    rw [hj] at g
    have fold : (95:Rat)/100*sigma=(95:Rat)/100000 := by decide +kernel
    simpa only [fold] using g
  · intro V vh hj hv good
    change V.base.task.read.pool=j at hj
    rw [q]
    have g := (atVisit V vh hv).2
    have h : A.goodFlag large W mask (outlierScale R) V.base.task.read.pool V.base.task.read.guest=true := by
      rwa [hj]
    have e := g h
    rwa [hj] at e

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
