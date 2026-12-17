module
public import BHPT.SmallCoreOrdinaryPhysical

@[expose] public section

/-! Turn both endpoint tests into explicit rational price sums.
The two endpoint events and the two classes of tests need not be
independent: only upper bounds and a single common trace are used. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun

namespace ForestRun

private theorem addLe {a b c d : Rat} (x : a≤b) (y : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr x) (Rat.add_le_add_left.mpr y)

def twoPrice (A B : List (Fin w)) (floor : Nat) (q : Rat) (W : List Nat) (limit : Nat) : Rat :=
  (q^(limit/2+1))⁻¹ * (contactPrice A floor q W+contactPrice B floor q W)

/-- One deterministic pair bound; dependence of both endpoint counts
on the same trace only requires a union inequality. -/
theorem paired_upper_tail (R : ForestRun w n) (A B : List (Fin w)) (W : List Nat)
    (weights : W.length=n) (floor : Nat) (floorPos : 0<floor) (size : R.enough floor)
    (q : Rat) (one : 1≤q) (limit : Nat) :
    R.mean (fun tr => Coins.indicator
      (decide (limit<weightedHits A W tr+weightedHits B W tr))) ≤ twoPrice A B floor q W limit := by
  let k := limit/2+1
  let a (tr : List (Fin w)) := Coins.indicator (decide (k≤weightedHits A W tr))
  let b (tr : List (Fin w)) := Coins.indicator (decide (k≤weightedHits B W tr))
  have union := mean_mono R _ (fun tr => a tr+b tr) (by
    intro tr _
    change Coins.indicator (decide (limit<weightedHits A W tr+weightedHits B W tr))≤a tr+b tr
    have nonneg (b : Bool) : 0≤Coins.indicator b := by cases b <;> decide
    by_cases heavy : limit<weightedHits A W tr+weightedHits B W tr
    · rw [show decide (limit<weightedHits A W tr+weightedHits B W tr)=true from decide_eq_true heavy]
      by_cases left : k≤weightedHits A W tr
      · have right0 := nonneg (decide (k≤weightedHits B W tr))
        change 1≤a tr+b tr
        have eq : a tr=1 := by simp [a,Coins.indicator,left]
        change 0≤b tr at right0
        rw [eq]
        grind
      · have right : k≤weightedHits B W tr := by dsimp [k] at left ⊢; omega
        have left0 := nonneg (decide (k≤weightedHits A W tr))
        change 1≤a tr+b tr
        have eq : b tr=1 := by simp [b,Coins.indicator,right]
        change 0≤a tr at left0
        rw [eq]
        grind
    · rw [show decide (limit<weightedHits A W tr+weightedHits B W tr)=false from decide_eq_false heavy]
      exact Rat.add_nonneg (nonneg _) (nonneg _))
  rw [mean_add] at union
  have qp : 0<q^k := Rat.pow_pos (by grind)
  have scaled := Rat.mul_le_mul_of_nonneg_left union (Rat.le_of_lt qp)
  rw [Rat.mul_add] at scaled
  have aa : q^k*R.mean a≤contactPrice A floor q W :=
    weighted_upper_tail R A W weights floor floorPos size q one k
  have bb : q^k*R.mean b≤contactPrice B floor q W :=
    weighted_upper_tail R B W weights floor floorPos size q one k
  have sum := Rat.le_trans scaled (addLe aa bb)
  have price := Rat.mul_le_mul_of_nonneg_left sum (Rat.le_of_lt (Rat.inv_pos.mpr qp))
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt qp),Rat.one_mul] at price
  exact price

end ForestRun

private theorem sum_map_mono (L : List α) (f g : α→Rat) (le : ∀ x∈L,f x≤g x) :
    (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => exact Rat.le_refl
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ForestRun.addLe (le x List.mem_cons_self) (ih (fun y hy => le y (List.mem_cons_of_mem _ hy)))

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

noncomputable def priceRoster (C : List (Edge G.order)) (L : List (Fin G.order))
    (miss : Fin w→List (Fin w)) (R : List (Edge w)) (floor : Nat) (q : Rat) (limit : Nat) : Rat :=
  (R.map fun e => twoPrice (miss e.low) (miss e.high) floor q
    (L.map (contactCount G (vertices C))) limit).sum

theorem expected_row_failures (C : List (Edge G.order)) (L : List (Fin G.order))
    (miss : Fin w → List (Fin w)) (R : List (Edge w)) (run : ForestRun w L.length) (floor : Nat)
    (floorPos : 0<floor) (enough : run.enough floor) (q : Rat) (one : 1≤q) (limit : Nat) :
    (R.map (fun e => run.mean (fun tr =>
      Coins.indicator (decide (limit<twoHits L C miss tr e))))).sum≤priceRoster C L miss R floor q limit := by
  exact sum_map_mono R _ _ (fun e _ =>
    paired_upper_tail run (miss e.low) (miss e.high) _ (List.length_map ..) floor floorPos enough q one limit)

/-- A finite explicit product budget suffices for the actual occupied
forest/row. The pricing parameters for the two tests may differ. -/
theorem from_explicit_prices {H : Graph w} (R : List (Edge w)) (same : R.length=r)
    (rn : R.Nodup) (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (anchor : Fin G.order) (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (qH qD : Rat) (qHOne : 1≤qH) (qDOne : 1≤qD)
    (j d B U : Nat) (dl : (2*K)*j≤d)
    (margin : 2*d+B < R.length) (reserve : B+U≤(anchorSlots G S.slots anchor).length)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (price : priceRoster (anchorSlots G S.slots anchor) forest miss R floor qH U+
      priceRoster S.slots forest miss R floor qD d/((B+1 : Nat):Rat)<1) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  refine S.from_forest_exposure R same rn matching available forest fn anchor miss run
    j d B U dl margin reserve real ?_
  have a := expected_row_failures (anchorSlots G S.slots anchor) forest miss R run floor
    floorPos enough qH qHOne U
  have b := expected_row_failures S.slots forest miss R run floor floorPos enough qD qDOne d
  have pos : 0<((B+1 : Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  simp only [Rat.div_def] at price ⊢
  have h := ForestRun.addLe a (Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (Rat.inv_pos.mpr pos)))
  grind

end OrdinarySlots
end BHPT.SmallCore
