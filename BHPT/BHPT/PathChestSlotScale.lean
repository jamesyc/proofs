module
public import BHPT.PathChestSlotBudget
public import BHPT.PathCaseNativeScale

@[expose] public section

/-! Only scalar inequalities for the six-interior menu. We take all
three pre-split error parameters equal, making the total error 385ζ. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary NativeSplit WeightedSplit
  BHPT.AtomPrep.PinMerge

def splitAmplifier (ζ : Rat) : Rat := (ζ^13)⁻¹
def splitPairCost (D : Rat) : Rat := 3792*D

theorem split_probability {ζ τ : Rat} (small : ζ≤τ/8) (τ1 : τ≤1) (a : Bool) :
    ζ≤matchingBit (1-ζ) a := by
  cases a <;> simp only [matchingBit,prescribedWeight] <;> grind only

private theorem pow_more {a : Rat} (p : 0<a) (q : a≤1)
    {r n : Nat} (rn : r≤n) : a^n≤a^r := by
  induction rn with
  | refl => exact Rat.le_refl
  | @step l _ ih =>
    have h := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt (Rat.pow_pos (n:=l) p))
    rw [Rat.pow_succ]
    rw [Rat.mul_one] at h
    exact Rat.le_trans h ih

private theorem pow_larger {a b : Rat} (p : 0<a) (q : a≤b)
    (n : Nat) : a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt p))
    exact Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt (Rat.pow_pos (n:=n) (show 0<b by grind only)))

theorem split_amplifier {ζ τ : Rat} (good : 0<ζ) (small : ζ≤τ/8) (τ1 : τ≤1)
    (a : Bool) (r : Nat) (rank : r≤2*6+1) :
    ((matchingBit (1-ζ) a)^r)⁻¹≤splitAmplifier ζ := by
  have q := split_probability small τ1 a
  have p := Rat.pow_pos (n:=r) (show 0<matchingBit (1-ζ) a by grind only)
  have z : ζ^13≤(matchingBit (1-ζ) a)^r := Rat.le_trans
    (pow_more good (by grind only) rank) (pow_larger good q r)
  have t := Rat.pow_pos (n:=13) good
  apply Rat.le_of_mul_le_mul_right _ p
  unfold splitAmplifier
  have h := Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt (Rat.inv_pos.mpr t))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt t)] at h

theorem split_rows (v m t : Nat) :
    (prelistStars v m t).length=2*t+AtomResourceCount t v m+m+v+v := by
  simp only [prelistStars_length,NativeSplit.prelist,List.length_append,List.length_map,
    List.length_flatMap,List.length_cons,List.length_nil,DegreeLedger.sum_map_const,
    List.length_finRange]

structure SampleRoom (v m t r : Nat) (D τ Δ : Rat) where
  ζ : Rat
  Samp : Nat
  K0 : Nat
  τ0 : 0<τ
  τ1 : τ≤1
  D1 : 1≤D
  pos : 0<ζ
  small : ζ≤τ/8
  gap : 385*ζ≤Δ
  start : 0<Samp
  rent : (r+1)*Samp≤v
  split : rawCutoff K0 ζ (exposure (splitAmplifier ζ*splitPairCost D) (splitAmplifier ζ*1) 13)≤Samp
  rows : 2*t+AtomResourceCount t v m+m+v+v≤Samp^K0
  cap : r*v.log2^3≤v
  big : bulkVacancyCutoff 6 8 17 (D*splitAmplifier ζ) (1-ζ) (D*splitAmplifier ζ) (1-ζ) ζ≤v

end BHPT.PathCase.StageG
