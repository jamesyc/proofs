module
public import BHPT.SmallCoreTinyMissed

@[expose] public section

/-! Integration of native mask stock, exact entered proportional
denominators, and the endpoint's missed-host costs. There is no
independence assumption between sample-adaptive tilt and the mask. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide TinyMeans MaskCoins.GlobalPools
open Chronology (Ledger Task options)
variable {F : Family b} {p r : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
  {kind : Task F p r→ChoiceKind} {weight : Fin b→Rat}
  {positive : ∀ x,0<weight x} {price : Ledger F r→Task F p r→Fin b→Rat}

/-- Explicit grouping of the supplied cell's actual type inventory. -/
def meanOf (P : SampleFactorial.PoolLayout b p) (A : List (SampleFactorial.Site b p))
    (x : Fin b) : Rat :=
  rowMass A (fun t => if t.pool=P.poolOf x then t.weight else 0)/poolMass (P:=P) x

structure Stock (P : SampleFactorial.PoolLayout b p) (A : List (SampleFactorial.Site b p))
    (x : Fin b) (flag : Fin p→Fin b→Bool) (eps : Rat) : Prop where
  centerLo : meanOf P A x/1000-eps≤rowMass A (siteMasked P x)/poolMass (P:=P) x
  centerHi : rowMass A (siteMasked P x)/poolMass (P:=P) x≤meanOf P A x/1000+eps
  outliers : rowMass A (siteBad P x flag)/poolMass (P:=P) x≤5*eps
  paired : ∀ y,y≠x→rowMass A (siteDouble P x y)/poolMass (P:=P) x≤(2:Rat)/10^6+eps
  scale : meanOf P A x≤(11:Rat)/10

theorem stock_of_checked (P : SampleFactorial.PoolLayout b p)
    (A : Fin 4→List (SampleFactorial.Site b p)) (x : Fin b) (g : Fin 4)
    (flag : Fin p→Fin b→Bool) (eps E : Rat) (eps0 : 0≤eps)
    (B : Pool b) (cap : ∀ g i,SampleFactorial.siteMass (A g) i (P.poolOf x)≤2)
    (book : B.stock=groupedBook A (P.poolOf x) cap)
    (checked : B.Checked sigma E P.mask)
    (err : E≤eps*poolMass (P:=P) x)
    (total : totalWeight B.stock g≤(11:Rat)/10*poolMass (P:=P) x)
    (perGuest : ∀ i,SampleFactorial.siteMass (A g) i (P.poolOf x)≤(101:Rat)/100)
    (bad : (((List.finRange b).filter (fun i => !flag (P.poolOf x) i)).length:Rat)≤4*eps*poolMass (P:=P) x) :
    Stock P (A g) x flag eps := by
  let q := poolMass (P:=P) x
  have q0 := poolMass_pos (P:=P) x
  have mean : totalWeight B.stock g/q=meanOf P (A g) x := by
    rw [book,grouped_total]
    rfl
  have mulMean : meanOf P (A g) x*q=totalWeight B.stock g := by
    rw [←mean,Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  have col := checked.reads g x
  rw [book,←regrouped_single P A x cap g] at col
  rw [book] at total mulMean
  have upper : meanOf P (A g) x≤(11:Rat)/10 := by
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [mulMean]
    exact total
  constructor
  · rw [←book] at col
    have c := col.1
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    change (meanOf P (A g) x/1000-eps)*q≤_
    rw [book] at c
    unfold sigma at c
    change E≤eps*q at err
    grind
  · rw [←book] at col
    have c := col.2
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    change _≤(meanOf P (A g) x/1000+eps)*q
    rw [book] at c
    unfold sigma at c
    change E≤eps*q at err
    grind
  · have charge := regrouped_bad P (A g) x flag (101/100) perGuest (by decide +kernel)
    have count := Rat.mul_le_mul_of_nonneg_left bad (by decide +kernel : (0:Rat)≤101/100)
    have sign := Rat.mul_nonneg eps0 (Rat.le_of_lt q0)
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    grind
  · intro y ne
    have joint := checked.joint g x y (fun e => ne e.symm)
    rw [book,←regrouped_double P A x y cap g] at joint
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    unfold sigma at joint
    change E≤eps*q at err
    grind
  · exact upper

variable {a : Fin b} {stop : Ledger F r→Bool} {S : Ledger F r}
  {T : List (Task F p r)} {Q : Weighted.Run b T.length}
  (D : Walk P mode a stop (choosePolicy P mode kind weight positive price) S T Q)

structure RowBudgets (D : Walk P mode a stop (choosePolicy P mode kind weight positive price) S T Q)
    (tr : List (Fin b)) (x : Fin b) (flag : Fin p→Fin b→Bool) (eps : Rat) : Prop where
  lower : ∀ V∈D.entered tr,V.base.task.read.pool=P.poolOf x→V.base.task.read.weight≠0→
    (95:Rat)/100000*poolMass (P:=P) x≤rowMass (options P mode V.base.before V.base.task) weight
  tight : ∀ V∈D.entered tr,V.base.task.read.pool=P.poolOf x→V.base.task.read.weight≠0→
    flag (P.poolOf x) V.base.task.read.guest=true→
      (sigma-2*eps)*poolMass (P:=P) x≤rowMass (options P mode V.base.before V.base.task) weight ∧
        rowMass (options P mode V.base.before V.base.task) weight≤(sigma+2*eps)*poolMass (P:=P) x

theorem forecast_upper (tr : List (Fin b)) (live : Q.Reached tr) (x : Fin b)
    (flag : Fin p→Fin b→Bool) (eps : Rat) (eps0 : 0≤eps) (eps1 : eps≤(1:Rat)/10^8)
    (w1 : weight x≤(102:Rat)/100)
    (stock : Stock P (T.map Task.read) x flag eps)
    (rows : RowBudgets D tr x flag eps)
    (ordinary : ∀ t∈T,kind t≠.proportional→t.read.weight=0) :
    rowMass (D.entered tr) (fun V => V.forecast (fun _ t y => if y=x then t.read.weight else 0))≤
      weight x*meanOf P (T.map Task.read) x+12500*eps := by
  let L := D.entered tr
  let M : Reads (Visits P mode kind weight positive price) := make x x flag
  have g (V : Visits P mode kind weight positive price) (seen : V∈L) :
      V.forecast (fun _ t y => if y=x then t.read.weight else 0)=M.mean (weight x) V :=
    (mean_exact V x x flag (rows.lower V seen) (ordinary _ (D.actual_task tr live V seen))).symm
  rw [rowMass_congr _ _ _ (fun V h => g V h)]
  have h (V : Visits P mode kind weight positive price) (seen : V∈L) (good : M.goodRow V=true) :
      (1:Rat)/1000-2*eps≤M.denominator V :=
    (denominator_good V x x flag eps eps0 good (rows.tight V seen)).1
  exact M.upper_list L eps _ _ eps0 eps1 stock.scale (Rat.le_of_lt (positive x)) w1 h
    (Rat.le_trans (prefix_masked D tr live x x flag) stock.centerHi)
    (Rat.le_trans (prefix_bad D tr live x x flag) stock.outliers)

theorem forecast_lower (tr : List (Fin b)) (live : Q.Reached tr) (safe : stop (D.realized tr)=false)
    (x : Fin b) (flag : Fin p→Fin b→Bool) (eps : Rat) (eps0 : 0≤eps) (eps1 : eps≤(1:Rat)/10^8)
    (w1 : weight x≤(102:Rat)/100)
    (stock : Stock P (T.map Task.read) x flag eps)
    (rows : RowBudgets D tr x flag eps)
    (ordinary : ∀ t∈T,kind t≠.proportional→t.read.weight=0)
    (missed : rowMass (D.entered tr) (make x x flag).missed≤eps) :
    weight x*meanOf P (T.map Task.read) x-12500*eps≤
      rowMass (D.entered tr) (fun V => V.forecast (fun _ t y => if y=x then t.read.weight else 0)) := by
  let L := D.entered tr
  let M : Reads (Visits P mode kind weight positive price) := make x x flag
  have g (V : Visits P mode kind weight positive price) (seen : V∈L) :
      V.forecast (fun _ t y => if y=x then t.read.weight else 0)=M.mean (weight x) V :=
    (mean_exact V x x flag (rows.lower V seen) (ordinary _ (D.actual_task tr live V seen))).symm
  rw [rowMass_congr _ _ _ (fun V h => g V h)]
  have h (V : Visits P mode kind weight positive price) (seen : V∈L) (good : M.goodRow V=true) :
      M.denominator V≤(1:Rat)/1000+2*eps :=
    (denominator_good V x x flag eps eps0 good (rows.tight V seen)).2
  have lo := stock.centerLo
  rw [←exact_masked D tr live safe x x flag] at lo
  exact M.lower_list L eps _ _ eps0 eps1 stock.scale (Rat.le_of_lt (positive x)) w1 h lo
    (Rat.le_trans (prefix_bad D tr live x x flag) stock.outliers) missed

theorem forecast_pair (tr : List (Fin b)) (live : Q.Reached tr) (x y : Fin b) (ne : y≠x)
    (flag : Fin p→Fin b→Bool) (eps : Rat) (eps1 : eps≤(1:Rat)/10^8)
    (w1 : weight x≤(102:Rat)/100) (stock : Stock P (T.map Task.read) x flag eps)
    (rows : RowBudgets D tr x flag eps)
    (ordinary : ∀ t∈T,kind t≠.proportional→t.read.weight=0) :
    rowMass (D.entered tr) (fun V =>
      V.forecast (fun _ t z => if z=x ∧ P.mask t.read.guest y=true then t.read.weight else 0))≤(3:Rat)/1000 := by
  let L := D.entered tr
  let M : Reads (Visits P mode kind weight positive price) := make x y flag
  have g (V : Visits P mode kind weight positive price) (seen : V∈L) :
      V.forecast (fun _ t z => if z=x ∧ P.mask t.read.guest y=true then t.read.weight else 0)=
        M.joint (weight x) V :=
    (joint_exact V x y flag (rows.lower V seen) (ordinary _ (D.actual_task tr live V seen))).symm
  rw [rowMass_congr _ _ _ (fun V h => g V h)]
  exact M.joint_list L eps _ eps1 (Rat.le_of_lt (positive x)) w1
    (Rat.le_trans (prefix_joint D tr live x y flag) (stock.paired y ne))

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
