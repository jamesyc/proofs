module
public import BHPT.SmallCoreDiffuseLeastMenus

@[expose] public section

/-! A positive terminal segment in the original list has enough
placements available at every fixed host after charging *all* true
misses to the already reached physical word. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
namespace Bench
variable (W : Bench C T R d)

noncomputable abbrev suffixStart (j : Fin 21) := W.plan.stopAt W.ip W.tag W.stock j
noncomputable abbrev suffix (j : Fin 21) := (W.moves j).drop (W.suffixStart j)
noncomputable abbrev early (j : Fin 21) := (W.moves j).take (W.suffixStart j)
noncomputable def fees (x : Fin b) (v : W.Entry) : Rat :=
  (actualTypeCharge (fun _ => true) v).missedFee (.owners C.owners) x

theorem fees_nonneg (x : Fin b) (v : W.Entry) : 0≤W.fees x v := by
  unfold fees Charge.missedFee
  split
  · exact (actualTypeCharge (fun _ => true) v).nonneg
  · exact Rat.le_refl

theorem fees_paid (nums : Fine ρ b T R d) (j : Fin 21) (x : Fin (cellSize b j)) :
    rowMass (W.rows.drop (W.suffixStart j)) (W.fees (location b j x))≤
      precision R/10^18*(cellSize b j:Rat)*exactMean F := by
  let a := location b j x
  let L : List W.Entry := W.rows
  let r := W.suffixStart j
  let f := W.fees a
  have s := W.stock
  have bill := W.plan.compiled_native_fee_bound W.ip (fun _ => true) W.enough W.mask
    W.sample W.D W.word W.reach W.safe s.t0 s.T0 s.big (Rat.le_trans s.ρfew (by decide +kernel))
    s.sizes (fun i => (s.near i).2) s.two s.core s.tip W.initialBad a (nums.micro _)
  have pos := rowMass_le (L.take r) (fun _ => 0) f (fun v _ => W.fees_nonneg a v)
  rw [rowMass_const,Rat.zero_mul] at pos
  have total : rowMass (L.take r) f+rowMass (L.drop r) f=rowMass L f := by
    have split := congrArg (fun rows => rowMass rows f) (List.take_append_drop r L)
    unfold rowMass at split
    erw [List.map_append,List.sum_append] at split
    exact split
  have rel : rowMass (L.drop r) f≤rowMass L f := by grind
  apply Rat.le_trans rel
  rw [show label a=j from location_label b j x] at bill
  apply Rat.le_trans bill
  have lower := Rat.le_trans (missed_down R s.big) (outlier_tenth s.big)
  have fee := Rat.mul_le_mul_of_nonneg_right lower
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=cellSize b j)) (Rat.le_of_lt s.t0))
  simp only [Rat.div_def,Rat.one_mul] at fee ⊢
  grind

theorem cost_visible (j : Fin 21) (x : Fin (cellSize b j)) (v : W.Entry) (vm : v∈W.rows) :
    (if W.mask v.base.task.read.guest (location b j x) then (W.plan.cost W.tag j v.base.task:Rat) else 0)≤
      (if allowedAt x (W.plan.localMove W.tag j v) then ((W.plan.localMove W.tag j v).weight:Rat) else 0)+
        W.fees (location b j x) v := by
  rw [local_weight]
  have nn := W.fees_nonneg (location b j x) v
  have p := Rat.natCast_nonneg (a:=W.plan.cost W.tag j v.base.task)
  by_cases mask : W.mask v.base.task.read.guest (location b j x)=true
  · rw [ite_eq_left mask]
    by_cases hit : allowedAt x (W.plan.localMove W.tag j v)=true
    · rw [ite_eq_left hit]
      grind
    · rw [ite_eq_right hit,Rat.zero_add]
      by_cases valid : W.plan.charged W.tag j v.base.task=true
      · obtain ⟨flags,here⟩ := Bool.and_eq_true_iff.mp valid
        have g := (Bool.and_eq_true_iff.mp flags).2
        have same := of_decide_eq_true here
        have missed : location b j x∉W.offer v :=
          fun h => hit ((allowedAt_iff _ _).mpr ((W.plan.local_allowed W.tag j v valid x).mpr h))
        have deny := W.plan.missed_good_banned W.ip (P:=W.layoutPost) (.owners C.owners)
          v.base.before v.base.task (W.D.walk.actual_task W.word W.reach v vm) g (location b j x) missed
          (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((location_label b j x).trans same.symm),mask⟩)
        rw [cost,ite_eq_left valid]
        change _≤(if location b j x∈v.base.before.block.coreBans
          v.base.task.read.guest v.base.task.original (.owners C.owners) then
          (tipCount (F v.base.task.read.guest) v.base.task.original:Rat) else 0)
        rw [ite_eq_left deny]
        exact Rat.le_refl
      · rw [cost,ite_eq_right valid,Rat.natCast_ofNat]
        exact nn
  · rw [ite_eq_right mask]
    split <;> grind

theorem visible_mass (j : Fin 21) (x : Fin (cellSize b j)) :
    columnWeight (W.plan.suffixBook W.ip W.tag W.stock j) W.mask 1 (location b j x)*exactMean F ≤
      (weight ((W.suffix j).filter (allowedAt x)):Rat)+
      rowMass (W.rows.drop (W.suffixStart j)) (W.fees (location b j x)) := by
  rw [suffix_column]
  unfold lastTasks
  rw [←W.schedule,←List.map_drop,rowMass_map]
  unfold suffix moves weight
  rw [←rowMass_nat,rowMass_filter,←List.map_drop,rowMass_map]
  erw [←rowMass_add]
  exact rowMass_le _ _ _ (fun v vm => W.cost_visible j x v (List.drop_subset _ _ vm))

theorem suffix_mass (j : Fin 21) : weight (W.suffix j)=
    mass (W.plan.lastTasks W.ip W.tag W.stock j) (W.plan.cost W.tag j) := by
  unfold weight suffix moves lastTasks mass
  rw [←W.schedule,←List.map_drop,←List.map_drop,List.map_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun v _ => W.plan.local_weight W.tag j v)
theorem suffix_paid (num : Fine ρ b T R d) (test : W.Test)
    (j : Fin 21) (x : Fin (cellSize b j)) (nonempty : W.suffixStart j≠0) :
    precision R/3000*(cellSize b j:Rat)*exactMean F≤
      (weight ((W.suffix j).filter (allowedAt x)):Rat) := by
  have raw := Rat.mul_le_mul_of_nonneg_right (test j (location b j x)) (Rat.le_of_lt W.stock.t0)
  rw [show ∀ a b c : Rat,(a-b)*c=a*c-b*c from by intros; grind,Rat.mul_assoc,suffix_total] at raw
  have total := ((W.plan.last_cost W.ip W.tag W.stock num.small j).1.resolve_left nonempty)
  have err := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans
    ((mask_costs W.stock.big num.eps).2.2.1 (cellSize b j))
    (Rat.mul_le_mul_of_nonneg_right (outlier_tenth W.stock.big) Rat.natCast_nonneg)) (Rat.le_of_lt W.stock.t0)
  have vis := W.visible_mass j x
  have fee := W.fees_paid num j x
  have pos := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (precision_pos W.stock.big))
    (Rat.natCast_nonneg (a:=cellSize b j))) (Rat.le_of_lt W.stock.t0)
  unfold target at total
  unfold sigma at raw
  grind

theorem raw_cap (x : Fin b) : W.raw x≤25000*exactMean F := by
  obtain ⟨left,_,inv,ending⟩ := W.D.endpoint W.word W.reach
  have empty := ending.resolve_right (by rw [W.safe]; decide)
  obtain ⟨done,hist,split,kept⟩ := inv
  have whole : done=W.plan.postTasks W.ip := by simpa [empty] using split.symm
  subst done
  have caps := (W.plan.guarded_good_prefix_caps W.ip kept (W.plan.actual_post_prefix W.ip (List.Subset.refl _))
    W.stock.sizes (fun i => (W.stock.near i).2) W.stock.tip W.stock.t0 (by have h:=W.enough;omega)
    (Rat.le_trans W.stock.ρfew (by decide +kernel))).2
  unfold raw
  cases tag : W.tag
  · exact (caps x).2
  · exact (caps x).1

theorem rejoin (j : Fin 21) : W.early j ++ W.suffix j=W.moves j := List.take_append_drop _ _

/-- Apply the Gram estimate only to witnesses determined by the *same*
walk. The identity of the witness set was not fixed before the draw. -/
theorem omitted_paid (num : Fine ρ b T R d) (test : W.Test)
    (j : Fin 21) (x : Fin (cellSize b j)) :
    (omitted (W.early j) (sees (terminalWitnesses (W.suffix j) x)):Rat)≤
      2*precision R*(cellSize b j:Rat)*exactMean F := by
  have p0 := Rat.le_of_lt (precision_pos W.stock.big)
  by_cases empty : W.suffixStart j=0
  · rw [early,empty,List.take_zero]
    change (0:Rat)≤_
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) p0)
      Rat.natCast_nonneg) (Rat.le_of_lt W.stock.t0)
  · apply W.poor_omitted num j (W.suffixStart j) _ (terminalWitnesses_nodup _ _)
    apply witnesses_large (P:=W.early j) (exactMean F) W.stock.t0 _ x p0
      (W.suffix_paid num test j x empty)
    intro y
    rw [W.rejoin j,W.raw_bill]
    exact W.raw_cap _

end Bench
end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
