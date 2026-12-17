module
public import BHPT.SmallCoreDiffuseLeastSuffix

@[expose] public section

/-! The placement comparison for both deterministic types. The same
measured sample is folded into the ordinary bill, not paid as a second
error term; the ordinary lower mass is recovered from the physical list. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

theorem posted_ordinary (j : Fin 21) (t0 : 0<exactMean F) :
    (mass (A.postTasks ip) (A.cost true j):Rat)=
    rowMass (List.finRange b) (fun i => rowMass (A.ordinarySites i)
      (fun u => if ip i u=j then (tipCount (F i) u:Rat) else 0)) := by
  have fold := A.ordinary_fold ip j (fun _ => 1)
  simp only [Rat.mul_one] at fold
  have eq : (mass (A.postTasks ip) (A.cost true j):Rat)=exactMean F*
      rowMass (A.postTasks ip) (fun s => if s.read.pool=j then A.normalizedOrdinary s else 0) := by
    rw [←rowMass_scale,←rowMass_nat]
    apply rowMass_congr
    intro u _
    by_cases ord : A.ordinaryFlag u=true
    · have yes : u.original∈A.ordinarySites u.read.guest := of_decide_eq_true ord
      have g : A.goodFlagNative u=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp yes).2).2
      by_cases here : u.read.pool=j
      · simp only [cost,charged,flag,ord,g,here,decide_true,Bool.and_true,ite_true,normalizedOrdinary]
        rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt t0)]
      · simp [cost,charged,flag,ord,g,here,Rat.mul_zero]
    · simp [cost,charged,flag,ord,normalizedOrdinary,Rat.mul_zero]
  rw [eq,fold,←rowMass_scale]
  apply rowMass_congr
  intro i _
  rw [ordinaryCell,←rowMass_scale]
  apply rowMass_congr
  intro u _
  by_cases here : ip i u=j
  · rw [ite_eq_left here,ite_eq_left here,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt t0)]
  · rw [ite_eq_right here,ite_eq_right here,Rat.mul_zero]

theorem ordinary_mass_bounds (j : Fin 21) (t0 : 0<exactMean F) (large : 462≤b)
    (joint : A.JointPools ip) :
    (92:Rat)/100*exactMean F*(cellSize b j:Rat)≤(mass (A.postTasks ip) (A.cost true j):Rat) ∧
    (mass (A.postTasks ip) (A.cost true j):Rat)≤(1078:Rat)/1000*exactMean F*(cellSize b j:Rat) := by
  rw [A.posted_ordinary ip j t0]
  have q0 := Rat.natCast_pos.mpr (cell_pos b large j)
  have low := Rat.mul_le_mul_of_nonneg_right (joint.1 j).1 (Rat.le_of_lt q0)
  rw [ordinaryMean,Rat.div_mul_cancel (Rat.ne_of_gt q0)] at low
  refine ⟨low,?_⟩
  have cap (i : Fin b) : rowMass (A.ordinarySites i)
      (fun u => if ip i u=j then (tipCount (F i) u:Rat) else 0)≤(49:Rat)/1000*exactMean F := by
    have g := (joint.1 j).2.2 i
    rw [←rowMass_nat] at g
    apply Rat.le_trans _ g
    exact rowMass_le _ _ _ (fun u _ => by split <;> exact Rat.le_refl)
  have hi := rowMass_le (List.finRange b) _ (fun _ => (49:Rat)/1000*exactMean F)
    (fun i _ => cap i)
  rw [rowMass_const,List.length_finRange] at hi
  have bound := Rat.natCast_le_natCast.mpr (cell_balanced b large j)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at bound
  have fee := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt t0)
  apply Rat.le_trans hi
  grind

namespace Bench
variable (W : Bench C T R d)

theorem ordinary_mass (j : Fin 21) (ord : W.tag=true) :
    (92:Rat)/100*exactMean F*(cellSize b j:Rat)≤(weight (W.moves j):Rat) ∧
    (weight (W.moves j):Rat)≤(1078:Rat)/1000*exactMean F*(cellSize b j:Rat) := by
  have eq : weight (W.moves j)=mass (W.plan.postTasks W.ip) (W.plan.cost W.tag j) := by
    unfold weight moves mass
    rw [←W.schedule,List.map_map,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v _ => W.plan.local_weight W.tag j v)
  rw [eq,ord]
  exact W.plan.ordinary_mass_bounds W.ip j W.stock.t0 W.enough W.joint

theorem seed_cap (x : Fin b) : (seedAt W.tag W.X x:Rat)≤(11:Rat)/1000*exactMean F := by
  unfold seedAt
  split
  · exact W.plan.actual_sample_cap W.sample W.stock.t0 W.stock.T0
      (Rat.le_trans W.stock.ρfew (by decide +kernel)) W.stock.core W.stock.tip x
  · exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt W.stock.t0)
theorem seed_covered (num : Fine ρ b T R d) (test : W.Test)
    (j : Fin 21) (x y : Fin (cellSize b j)) :
    W.seed j x≤final (W.seed j) (W.early j ++ W.suffix j) y := by
  by_cases ord : W.tag=true
  · have hi : precision R≤(1:Rat)/1000 := by
      have e := Rat.natCast_le_natCast.mpr W.stock.big
      rw [Rat.natCast_ofNat] at e
      exact Rat.le_trans (reciprocal_anti _ _ (by decide +kernel) e) (by decide +kernel)
    refine cell_seed_covered ?_ (cell_pos _ W.enough j)
      _ W.stock.t0 (Rat.le_of_lt (precision_pos W.stock.big)) hi
      (fun i => W.seed_cap _) ?_ ?_ (W.omitted_paid num test j) ?_ x y
    · rw [W.rejoin]; exact (W.moves_legal j).1
    · rw [W.rejoin]; exact (W.ordinary_mass j ord).1
    · rw [W.rejoin]; exact W.paid_steps num j
    · rw [W.suffix_mass]; exact (W.plan.last_cost W.ip W.tag W.stock num.small j).2
  · rw [seed,seedAt,ite_eq_right ord]; exact Nat.zero_le _

theorem pair_comparison (num : Fine ρ b T R d) (test : W.Test)
    (j : Fin 21) (x y : Fin (cellSize b j)) :
    W.adjusted (location b j x) ≤ W.adjusted (location b j y)+13000*precision R*exactMean F := by
  rw [←W.moves_bill,←W.moves_bill,←W.rejoin j]
  refine cell_spread_seed ?_ (micro_large W.stock.big W.stock.T0 _ (num.micro j))
    _ W.stock.t0 (Rat.le_of_lt (precision_pos W.stock.big)) ?_ ?_ (W.omitted_paid num test j)
    ?_ (W.seed_covered num test j) x y
  · rw [W.rejoin]; exact (W.moves_legal j).1
  · rw [W.rejoin]; exact W.paid_steps num j
  · rw [W.rejoin]; exact W.paid_menus num j
  · rw [W.suffix_mass]; exact (W.plan.last_cost W.ip W.tag W.stock num.small j).2

theorem adjusted_spread (num : Fine ρ b T R d) (test : W.Test) :
    CellSpread W.adjusted (13000*precision R*exactMean F) := by
  intro x y same
  have comp := W.pair_comparison num test (label x)
    (collapse W.enough (label x) x) (collapse W.enough (label x) y)
  rw [collapse_left _ _ _ rfl,collapse_left _ _ _ same.symm] at comp
  exact comp

theorem raw_mass (j : Fin 21) :
    rowMass (List.finRange (cellSize b j)) (fun i => W.raw (location b j i))=
      (weight (W.moves j):Rat) := by
  rw [rowMass_congr _ _ _ (fun i _ => (W.raw_bill j i).symm),rowMass_nat,total_final]
  simp [mass_const]

/-- Before paying any internal edge, the *unadjusted* ordinary ticket
inventory is simultaneously between .90t and 1.10t at every host. -/
theorem ordinary_bands (num : Fine ρ b T R d) (test : W.Test)
    (ord : W.tag=true) (small : precision R≤sampleAlpha/1000000) (x : Fin b) :
    (90:Rat)/100*exactMean F≤W.raw x ∧ W.raw x≤(11:Rat)/10*exactMean F := by
  let j := label x
  let u := (2:Rat)/100*exactMean F
  let L := List.finRange (cellSize b j)
  let f (i) := W.raw (location b j i)
  have oscillation (a c : Fin b) (same : label a=label c) : W.raw a≤W.raw c+u := by
    have cmp := W.adjusted_spread num test a c same
    unfold adjusted at cmp
    have ai := Rat.natCast_nonneg (a:=seedAt W.tag W.X a)
    have ci := W.seed_cap c
    have small' := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt W.stock.t0)
    have t0 := W.stock.t0
    unfold u
    unfold sampleAlpha at small'
    grind
  have hi := rowMass_le L f (fun _ => W.raw x+u)
    (fun i _ => oscillation _ _ (location_label b j i))
  have lo := rowMass_le L (fun _ => W.raw x-u) f
    (fun i _ => by
      have v := oscillation x _ (location_label b j i).symm
      unfold f; grind)
  unfold L f at hi lo
  rw [rowMass_const,W.raw_mass,List.length_finRange] at hi lo
  obtain ⟨q,r⟩ := W.ordinary_mass j ord
  have q0 := Rat.natCast_pos.mpr (cell_pos b W.enough j)
  have t := Rat.mul_pos W.stock.t0 q0
  unfold u at hi lo
  constructor <;> apply Rat.le_of_mul_le_mul_right _ q0 <;> grind

end Bench

theorem Accepted.other_spread (W : Accepted C T R d z)
    (num : Fine ρ b T R d) (test : TerminalTest W) :
    CellSpread W.other (13000*precision R*exactMean F) := by
  intro x y same
  have cmp := W.bench.adjusted_spread num test x y same
  change (0:Rat)+W.other x≤0+W.other y+_ at cmp
  simpa only [Rat.zero_add] using cmp


end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
