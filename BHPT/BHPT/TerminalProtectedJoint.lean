module
public import BHPT.TerminalProtectedJointRows
public import BHPT.PathCaseRawThinHook
public import BHPT.AtomBulkOuterHook

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge PathCase
variable {v g : Nat}

def ProtectedExtra (p ε : Rat) (keep : NativePort v g→Bool) : Prop :=
  ∃ w∈outcomes (RawThin.coordinates v g),RawThin.realKeep w=keep ∧
    ∀ t : RawStockLabel v g,
      Box (scoreOf t.terms (RawThin.raw w)-expectation (fun _=>p) (allProtection v g) (scoreOf t.terms))
        (ε*(v:Rat))

def terminalProtectionCutoff (K : Nat) (ε : Rat) : Nat := RawThin.hookCutoff (8*K) 3 1 ε

theorem protected_stock_hook (K : Nat) (K6 : 6≤K) (p ε : Rat) (p0 : 0<p) (p1 : p≤1) (e0 : 0<ε)
    (big : terminalProtectionCutoff K ε≤v) (small : g≤2*v) :
    OuterKeepHook v g (8*K) (sampleScale v) (fun _ => 1-p) ε (ProtectedExtra p ε) := by
  intro L many native
  let Q := sampleScale v
  let T := rawStockLabels v g
  let R := RawStockLabel.normalizedRows (v:=v) (g:=g)
  have bv := (Nat.max_le.mp (show RawThin.hookCutoff (8*K) 3 1 ε≤v from big))
  have v0 : 0<v := by omega
  have Q0 : 0<Q := sample_scale_pos v
  have Q2 : 2≤Q := by
    have x := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr (show 2^4≤v from bv.1)
    change 2≤2^(v.log2/4)
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v.log2/4 by omega)
  have Qle : Q≤v := Nat.le_trans
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right Q0 (by decide : 1≤4)) (sample_scale_fourth v v0)
  have ul : (v:Rat)⁻¹≤(Q:Rat)⁻¹ := by
    have q := div_le_of_denominator (by decide : (0:Rat)≤1) (Rat.natCast_pos.mpr Q0) (Rat.natCast_le_natCast.mpr Qle)
    simpa only [Rat.div_def,Rat.one_mul] using q
  have lv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have lQ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr Q0))
  let h := rawCutoff (8*K+1) ε (RawThin.hookCost 3 1)
  have larger : h≤Q := by
    have b := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr (show 2^(4*h)≤v from bv.2)
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=h)))
      (Nat.pow_le_pow_right (by decide : 0<2) (show h≤v.log2/4 by omega))
  have Tbound : T.length≤Q^(8*K) :=
    sample_scale_test_count v T.length K bv.1
      (Nat.le_trans (raw_stock_label_budget (by omega) small) (Nat.pow_le_pow_right v0 K6))
  have all : T.length+L.length≤Q^(8*K+1) := by
    rw [Nat.pow_succ]
    have r := Nat.mul_le_mul_left (Q^(8*K)) Q2
    change L.length≤Q^(8*K) at many
    omega
  have upper (t : RawStockLabel v g) (a : Address v g) : sensitivity (R t) a≤(v:Rat)⁻¹ := by
    rw [RawStockLabel.normalized_width]
    have q := Rat.mul_le_mul_of_nonneg_left (t.width a) lv
    rwa [Rat.mul_one] at q
  have width (t : RawStockLabel v g) (a : Address v g) :
      0≤sensitivity (R t) a ∧ HasWidth (score (R t)) a (sensitivity (R t) a) ∧
      sensitivity (R t) a≤RawThin.hookCost 3 1/(Q:Rat) := by
    have q : (1:Rat)≤RawThin.hookCost 3 1 := by decide +kernel
    exact ⟨WeightedSplit.sensitivity_nonneg _ _,score_has_width _ _,
      Rat.le_trans (upper t a) (Rat.le_trans ul (by
        have e := Rat.mul_le_mul_of_nonneg_right q lQ
        rwa [Rat.one_mul] at e))⟩
  have square (t : RawStockLabel v g) :
      ((RawThin.coordinates v g).map fun a =>
        RawThin.probability p p (fun _=>p) a*sensitivity (R t) (RawThin.base a)*
          sensitivity (R t) (RawThin.base a)).sum≤RawThin.hookCost 3 1/(Q:Rat) := by
    let d (a : RawThin.Address v g) := sensitivity (R t) (RawThin.base a)
    have real (a : RawThin.Address v g) := RawThin.law p p (fun _=>p) ⟨Rat.le_of_lt p0,p1⟩ p0 p1
      (fun _=>⟨Rat.le_of_lt p0,Rat.le_refl⟩) a
    have b := rat_sum_map_le (RawThin.coordinates v g) _ (fun a => (v:Rat)⁻¹*d a) (by
      intro a _
      have d0 := WeightedSplit.sensitivity_nonneg (R t) (RawThin.base a)
      have h := Rat.mul_le_mul_of_nonneg_right (real a).2 d0
      change _≤1*d a at h
      rw [Rat.one_mul] at h
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h (upper t (RawThin.base a))) d0)
    rw [rat_sum_map_scale] at b
    have n := RawThin.width_total (R t) 3 (fun u m => (t.normalized_quality u m).2)
    have N := Rat.le_trans n (Rat.mul_le_mul_of_nonneg_left (t.normalized_sum v0) (by decide +kernel : (0:Rat)≤2*((3:Nat):Rat)))
    have E := Rat.mul_le_mul_of_nonneg_left N lv
    have U := Rat.mul_le_mul_of_nonneg_left ul (by decide : (0:Rat)≤6)
    have Q := Rat.mul_le_mul_of_nonneg_right (show (6:Rat)≤RawThin.hookCost 3 1 by decide +kernel) lQ
    have key : (2:Rat)*((3:Nat):Rat)*1=6 := by decide +kernel
    rw [key,Rat.mul_comm ((v:Rat)⁻¹) (6:Rat)] at E
    exact Rat.le_trans b (Rat.le_trans E (Rat.le_trans U Q))
  obtain ⟨w,wo,keep,raw,paid⟩ := RawThin.choose_with_native Q (8*K+1) (RawThin.hookCost 3 1) ε p p (fun _=>p)
    (by decide +kernel) (by decide +kernel) e0 ⟨Rat.le_of_lt p0,p1⟩ p0 p1 (fun _=>⟨Rat.le_of_lt p0,Rat.le_refl⟩) larger
    T L all R id (fun t a => sensitivity (R t) a) (fun t _ u m => (t.normalized_quality u m).1)
    (fun t _ a => width t a) (fun t _ => square t) native
  refine ⟨RawThin.realKeep w,keep,⟨w,wo,rfl,?_⟩,?_⟩
  · intro t
    have E := raw t (raw_stock_label_mem t)
    have P : PathCase.rawLaw p (fun _ : Fin g => p)=(fun _ : Address v g => p) := by funext a; cases a <;> rfl
    change Box (score t.normalizedRows (RawThin.raw w)-
      expectation (PathCase.rawLaw p (fun _ => p)) (allProtection v g) (score t.normalizedRows)) ε at E
    rw [P,show score t.normalizedRows=(fun u => (v:Rat)⁻¹*scoreOf t.terms u) from funext (t.normalized_score),exp_scale] at E
    have F := E.mul (show Box (v:Rat) (v:Rat) from ⟨by have q : 0≤(v:Rat) := Rat.natCast_nonneg; grind,Rat.le_refl⟩)
    have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
    have X : ((v:Rat)⁻¹*scoreOf t.terms (RawThin.raw w)-
        (v:Rat)⁻¹*expectation (fun _=>p) (allProtection v g) (scoreOf t.terms))*(v:Rat)=
          scoreOf t.terms (RawThin.raw w)-expectation (fun _=>p) (allProtection v g) (scoreOf t.terms) := by grind
    rwa [X] at F
  · intro t m
    have e : RawThin.keepLaw p p=(fun _ : NativePort v g=>1-p) := by funext a; cases a <;> rfl
    change GoodRead _ _ _ _ _
    unfold GoodRead
    rw [←e]
    exact paid t m

end BHPT.TerminalMoments
