module
public import BHPT.SmallCoreOwnerGeometry
public import BHPT.SmallCoreOwnerNumeric
public import BHPT.SmallCorePairRowSums
public import BHPT.SmallCoreForestSelect

@[expose] public section

/-! Finite exact expansion union score on the actual diffuse draw
law. Bound for one hit is composed before taking the expectation. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs

theorem mean_test_sum (R : ForestRun w n) (A : List α) (f : α→List (Fin w)→Rat) :
    R.mean (fun tr => rowMass A (fun i => f i tr))=rowMass A (fun i => R.mean (f i)) :=
  R.mean_sum A f

theorem hitAll_nonneg (B : List (Fin w)) (L : List Bool) (tr : List (Fin w)) :
    0≤hitAll B L tr := by
  induction L generalizing tr with
  | nil => change (0:Rat)≤1; decide
  | cons a L ih =>
    cases tr with
    | nil => exact Rat.le_refl
    | cons x tr =>
      unfold hitAll
      split
      · exact Rat.le_refl
      · exact ih tr

theorem test_not_too_large (A : List α) (f : α→Rat) (nonneg : ∀ y∈A,0≤f y)
    (x : α) (used : x∈A) : f x≤rowMass A f := by
  induction A with
  | nil => exact False.elim (List.not_mem_nil used)
  | cons a A ih =>
    have a0 := nonneg a List.mem_cons_self
    have others (y : α) (ym : y∈A) := nonneg y (List.mem_cons_of_mem a ym)
    change f x≤f a+rowMass A f
    rcases List.mem_cons.mp used with eq | mem
    · subst a
      have all := rowMass_le A (fun _ => 0) f others
      rw [rowMass_const,Rat.zero_mul] at all
      grind
    · have t := ih others mem
      grind

def expansionTests (b a j : Nat) : List (List (Fin b) × List (Fin a)) :=
  (selections (List.finRange b) j).flatMap fun X =>
    (selections (List.finRange a) (3*j)).map (Prod.mk X)

theorem expansionTests_length (b a j : Nat) :
    (expansionTests b a j).length=selectionCount b j*selectionCount a (3*j) := by
  simp only [expansionTests,List.length_flatMap,List.length_map,selections_size,List.length_finRange]
  rw [DegreeLedger.sum_map_const,selections_size,List.length_finRange,Nat.mul_comm]

def expansionScore (tr : List (Fin a)) (b j : Nat) : Rat :=
  rowMass (expansionTests b a j) (fun x => hitAll x.2 (expansionFlags x.1) tr)

theorem expansionScore_bound (b : Nat) (bMin : ownerCutoff≤b)
    (R : ForestRun (b/100) (8*b)) (live : R.enough (b/200))
    (j : Nat) (jPos : 0<j) (small : expansionCeiling*j≤b) :
    R.mean (fun tr => expansionScore tr b j) ≤ 1/(probabilityBase:Rat)^j := by
  let Q := (((3*j:Nat):Rat)/(b/200:Nat))^(8*j)
  have pos : 0<b/200 := by unfold ownerCutoff at bMin; omega
  have point (e : List (Fin b) × List (Fin (b/100))) (mem : e∈expansionTests b (b/100) j) :
      R.mean (hitAll e.2 (expansionFlags e.1))≤Q := by
    obtain ⟨X,xm,source⟩ := List.mem_flatMap.mp mem
    obtain ⟨K,km,rfl⟩ := List.mem_map.mp source
    have x := selections_sound xm
    have k := selections_sound km
    have nd := (List.nodup_finRange _).sublist x.2
    simpa only [Q,x.1,k.1] using expansion_probability (b/200) pos live X nd K
  unfold expansionScore
  rw [mean_test_sum]
  apply Rat.le_trans (rowMass_le _ _ (fun _ => Q) point)
  rw [rowMass_const,expansionTests_length]
  have hb : b/100≤b := by omega
  have good := expansion_probability_budget b (b/100) j bMin hb jPos small
  push_cast
  simpa only [Q,Rat.mul_comm] using good

def expandBudget (m : Nat) : Rat :=
  rowMass (List.range m) (fun i => 1/(probabilityBase:Rat)^(i+1))

theorem expandBudget_small (m : Nat) : expandBudget m≤(2:Rat)/probabilityBase := by
  let q : Rat := 1/(probabilityBase:Rat)
  have q0 : 0≤q := by decide +kernel
  have q2 : q≤(1:Rat)/2 := by decide +kernel
  have denom : (probabilityBase:Rat)≠0 := by decide +kernel
  have one_pow (j : Nat) : (1:Rat)^j=1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Rat.pow_succ,ih,Rat.one_mul]
  have eqPow (m : Nat) : q^m=1/(probabilityBase:Rat)^m := by
    have e : q^m*(probabilityBase:Rat)^m=(1:Rat)^m := ratio_power_denominator 1 (probabilityBase:Rat) denom m
    have positive : 0<(probabilityBase:Rat)^m := Rat.pow_pos (by decide +kernel)
    apply Rat.le_antisymm
    · apply le_div_from_mul positive
      rw [e,one_pow]
      exact Rat.le_refl
    · apply div_le_from_mul positive
      rw [e,one_pow]
      exact Rat.le_refl
  have simple : rowMass (List.range m) (fun i => q^(i+1))≤2*q := by
    induction m with
    | zero => change (0:Rat)≤2*q; grind
    | succ m ih =>
      have step : rowMass (List.range (m+1)) (fun i => q^(i+1))=
          q+q*rowMass (List.range m) (fun i => q^(i+1)) := by
        rw [List.range_succ_eq_map]
        change q^(0+1)+rowMass ((List.range m).map Nat.succ) (fun i => q^(i+1))=_
        rw [rowMass_map]
        have eq : (fun i : Nat => q^(i.succ+1)) = fun i => q*q^(i+1) := by
          funext i
          rw [show i.succ+1=(i+1)+1 by omega,Rat.pow_succ,Rat.mul_comm]
        rw [eq,rowMass_scale]
        simp
      rw [step]
      have h := Rat.mul_le_mul_of_nonneg_left ih q0
      have t := Rat.mul_le_mul_of_nonneg_right q2 (show 0≤2*q by grind)
      grind
  unfold expandBudget
  have t := rowMass_congr (List.range m) _ _ (fun i _ => (eqPow (i+1)).symm)
  rw [t]
  change _≤(2:Rat)/probabilityBase
  exact Rat.le_trans simple (by unfold q; grind)

end BHPT.SmallCore.DiffuseOwner
