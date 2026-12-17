module
public import BHPT.SmallCoreTinyGrouped

@[expose] public section

/-! Interpret the tiny compensator arithmetic on the exact entered
hybrid visits, including original physical-palette denominators and
arbitrarily distant second-mask host labels. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide TinyMeans
open Chronology (Ledger Task options)
variable {F : Family b} {r p : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {kind : Task F p r→ChoiceKind} {weight : Fin b→Rat}
variable {positive : ∀ x,0<weight x} {price : Ledger F r→Task F p r→Fin b→Rat}

abbrev Visits (P : SampleFactorial.PoolLayout b p) (mode : Mode b)
    (kind : Task F p r→ChoiceKind) (weight : Fin b→Rat) (positive : ∀ x,0<weight x)
    (price : Ledger F r→Task F p r→Fin b→Rat) :=
  Entered (choosePolicy P mode kind weight positive price)

variable (V : Visits P mode kind weight positive price)

def poolMass (x : Fin b) : Rat := (P.poolSize (P.poolOf x):Rat)

theorem poolMass_pos (x : Fin b) : 0<poolMass (P:=P) x := by
  unfold poolMass SampleFactorial.PoolLayout.poolSize SampleFactorial.PoolLayout.inPool
  apply Rat.natCast_pos.mpr
  apply List.length_pos_iff_exists_mem.mpr
  exact ⟨x,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true rfl⟩⟩

noncomputable def legalDen (x : Fin b) : Rat :=
  if V.base.task.read.pool=P.poolOf x ∧ V.base.task.read.weight≠0 then
    max ((95:Rat)/100000) (rowMass (options P mode V.base.before V.base.task) weight /
      poolMass (P:=P) x) else sigma

theorem legal_floor (x : Fin b) : (95:Rat)/100000≤legalDen V x := by
  unfold legalDen
  split
  · rw [Rat.max_def]
    split <;> grind
  · decide +kernel

noncomputable def make (x y : Fin b) (flag : Fin p→Fin b→Bool) :
    Reads (Visits P mode kind weight positive price) where
  mass v := v.base.task.read.weight/poolMass (P:=P) x
  mass0 v := Rat.mul_nonneg v.base.task.read.weight0
    (Rat.le_of_lt (Rat.inv_pos.mpr (poolMass_pos (P:=P) x)))
  inMask v := P.allows v.base.task.read.guest v.base.task.read.pool x
  offered v := decide (x∈options P mode v.base.before v.base.task)
  goodRow v := flag (P.poolOf x) v.base.task.read.guest
  secondMask v := P.mask v.base.task.read.guest y
  denominator v := legalDen v x
  withinMask v h := Chronology.option_in_mask P mode v.base.before v.base.task x (of_decide_eq_true h)
  denomLow v := legal_floor v x

theorem denominator_good (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (eps : Rat) (e0 : 0≤eps)
    (good : flag (P.poolOf x) V.base.task.read.guest=true)
    (phys : V.base.task.read.pool=P.poolOf x→V.base.task.read.weight≠0→
      flag (P.poolOf x) V.base.task.read.guest=true→
      (sigma-2*eps)*poolMass (P:=P) x≤rowMass (options P mode V.base.before V.base.task) weight ∧
        rowMass (options P mode V.base.before V.base.task) weight≤(sigma+2*eps)*poolMass (P:=P) x) :
    sigma-2*eps≤(make x y flag).denominator V ∧ (make x y flag).denominator V≤sigma+2*eps := by
  change sigma-2*eps≤legalDen V x ∧ legalDen V x≤sigma+2*eps
  unfold legalDen
  by_cases yes : V.base.task.read.pool=P.poolOf x ∧ V.base.task.read.weight≠0
  · rw [ite_eq_left yes,Rat.max_def]
    have q0 := poolMass_pos (P:=P) x
    have g := phys yes.1 yes.2 good
    have lo : sigma-2*eps≤rowMass (options P mode V.base.before V.base.task) weight/poolMass (P:=P) x := by
      apply Rat.le_of_mul_le_mul_right _ q0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
      exact g.1
    have hi : rowMass (options P mode V.base.before V.base.task) weight/poolMass (P:=P) x≤sigma+2*eps := by
      apply Rat.le_of_mul_le_mul_right _ q0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
      exact g.2
    unfold sigma at *
    split <;> constructor <;> grind
  · rw [ite_eq_right yes]
    unfold sigma
    constructor <;> grind

theorem normalized_ratio (z w q d : Rat) (q0 : 0<q) :
    z/q*w/(d/q)=z*w/d := by
  simp only [Rat.div_def,Rat.inv_mul_rev,Rat.inv_inv]
  have a := Rat.inv_mul_cancel q (Rat.ne_of_gt q0)
  grind

theorem mean_exact (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (floor : V.base.task.read.pool=P.poolOf x→V.base.task.read.weight≠0→
      (95:Rat)/100000*poolMass (P:=P) x≤rowMass (options P mode V.base.before V.base.task) weight)
    (nonordinary : kind V.base.task≠.proportional→V.base.task.read.weight=0) :
    (make x y flag).mean (weight x) V=
      V.forecast (fun _ t z => if z=x then t.read.weight else 0) := by
  by_cases w0 : V.base.task.read.weight=0
  · have empty := V.forecast_zero (fun _ t z => if z=x then t.read.weight else 0) (by intro z; simp [w0])
    rw [empty]
    unfold Reads.mean
    change (if decide (x∈options P mode V.base.before V.base.task) then
      V.base.task.read.weight/poolMass (P:=P) x*weight x/legalDen V x else 0)=0
    simp [w0,Rat.div_def,Rat.zero_mul]
  · have ordinary : kind V.base.task=.proportional := by
      by_cases e : kind V.base.task=.proportional
      · exact e
      · exact False.elim (w0 (nonordinary e))
    rw [V.actual_weighted ordinary]
    unfold Reads.mean
    change (if decide (x∈options P mode V.base.before V.base.task) then
      V.base.task.read.weight/poolMass (P:=P) x*weight x/legalDen V x else 0)=_
    by_cases e : x∈options P mode V.base.before V.base.task
    · have pair := Chronology.option_in_mask P mode V.base.before V.base.task x e
      simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true,decide_eq_true_eq] at pair
      have j : V.base.task.read.pool=P.poolOf x := pair.1.symm
      have q0 := poolMass_pos (P:=P) x
      have lo : (95:Rat)/100000≤rowMass (options P mode V.base.before V.base.task) weight/poolMass (P:=P) x := by
        apply Rat.le_of_mul_le_mul_right _ q0
        rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
        exact floor j w0
      rw [ite_eq_left e,ite_eq_left (decide_eq_true e),legalDen,ite_eq_left ⟨j,w0⟩,Rat.max_def]
      rw [ite_eq_left lo]
      exact normalized_ratio _ _ _ _ q0
    · simp [e]

theorem joint_exact (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (floor : V.base.task.read.pool=P.poolOf x→V.base.task.read.weight≠0→
      (95:Rat)/100000*poolMass (P:=P) x≤rowMass (options P mode V.base.before V.base.task) weight)
    (nonordinary : kind V.base.task≠.proportional→V.base.task.read.weight=0) :
    (make x y flag).joint (weight x) V=
      V.forecast (fun _ t z => if z=x ∧ P.mask t.read.guest y=true then t.read.weight else 0) := by
  unfold Reads.joint
  change (if P.mask V.base.task.read.guest y then (make x y flag).mean (weight x) V else 0)=_
  rw [mean_exact V x y flag floor nonordinary]
  cases h : P.mask V.base.task.read.guest y
  · rw [ite_eq_right (by decide),V.forecast_zero]
    intro z
    simp [h]
  · rw [ite_eq_left rfl]
    unfold Entered.forecast
    apply V.row.law.average_eq
    intro z
    simp [h]

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
