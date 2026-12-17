module
public import BHPT.TerminalNativeTipRun
public import BHPT.AtomDecompFamily
public import BHPT.TerminalMergeCalibration

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open TerminalMoments

/-- Admission is cubic in the actual lower-pile multiplier. Pay it
out of a fixed positive fraction of the host using the existing
amplification and fourth-power budgets. -/
def sourceAdmissionCutoff (C j : Nat) (θ : Rat) :=
  max 1 (max (sampleScaleCutoff (natCeil (6/θ))) (commonAmplificationCutoff C j))

theorem source_admission_from_cutoff (C j : Nat) (θ : Rat) (θ0 : 0<θ)
    (v P : Nat) (large : sourceAdmissionCutoff C j θ≤v)
    (poly : P≤2^(C*(v.log2.log2+1)^j)) :
    2*(admissionLimit P:Rat)≤θ*(v:Rat) := by
  let b := sampleScale v
  have v0 : 0<v := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_max_left ..) large)
  have b0 : 0<b := sample_scale_pos v
  have a := common_amplification_from_cutoff C j v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) large)
  have p : P≤b := Nat.le_trans poly a
  have room := sample_scale_from_cutoff (natCeil (6/θ)) v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) large)
  have fee := Rat.le_trans (natCeil_between (6/θ)
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr θ0)))).1
    (Rat.natCast_le_natCast.mpr room)
  have c := Rat.mul_le_mul_of_nonneg_right fee (Rat.le_of_lt θ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt θ0)] at c
  have b3 : b≤b^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right b0 (by decide : 1≤3)
  have cub : P*(2*P*P)≤2*b^3 := by
    calc
      P*(2*P*P) ≤ b*(2*b*b) := Nat.mul_le_mul p
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 p) p)
      _ = 2*b^3 := by rw [show b^3=b*b*b by simp [Nat.pow_succ]]; ac_rfl
  have debt : 2*admissionLimit P≤6*b^3 := by
    unfold admissionLimit
    omega
  have pay := Rat.mul_le_mul_of_nonneg_right c (Rat.natCast_nonneg (a:=b^3))
  have fourth := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (sample_scale_fourth v v0)) (Rat.le_of_lt θ0)
  have r := Rat.natCast_le_natCast.mpr debt
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow] at r pay fourth
  rw [show (b:Rat)^4=(b:Rat)*(b:Rat)^3 by rw [Rat.pow_succ,Rat.mul_comm]] at fourth
  have identity : (b:Rat)*θ*(b:Rat)^3=θ*((b:Rat)*(b:Rat)^3) := by rw [Rat.mul_comm (b:Rat) θ,Rat.mul_assoc]
  change 6 * (b:Rat)^3 ≤ (b:Rat)*θ*(b:Rat)^3 at pay
  rw [identity] at pay
  exact Rat.le_trans r (Rat.le_trans pay fourth)

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge
variable {g v K w l : Nat} {F : Family g}
variable (S : Stage F K w l v) (A : S.Crops)

/-- One specific integer minimum pile and one multiplier serve the
greedy admissions and the actual later degree calibration. -/
theorem actual_pin_floor (c : AnchorScale w K v) :
    let k := (baseCut w K v+1)/2
    0<k ∧ v≤(2*hubQuota w K v)*k ∧
      ∀ i x,x∈(S.result A i).hubs→k≤((S.result A i).pins x).length := by
  let b := baseCut w K v
  let k := (b+1)/2
  intro _
  have pos : 0<k := by have h := c.room; change 8*(hubQuota w K v+1)≤b at h; dsimp [k]; omega
  have ceil : b≤2*k := by dsimp [k]; omega
  refine ⟨pos,Nat.le_trans c.cover (Nat.le_trans (Nat.mul_le_mul_right _ ceil)
    (Nat.le_of_eq (by ac_rfl))),fun i x hx => ?_⟩
  have h := S.pinned A i hx
  change b≤2*((S.result A i).pins x).length at h
  omega

end BHPT.AtomPrep.Decomp.Stage

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K w l n : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {T : Decomp.Stage F K w l v} {crop : T.Crops}
variable {R : D.Expansion} {X : (T.result crop).Scaffold v} (J : TipBook R X n)
variable {C : SColorScale}

/-- On the actual crop and tip book, admissions have spare room and
the literal roster satisfies both bounds needed by the common draw. -/
theorem source_capacity_from_crop {B : NativeBank v g} (S : Tape J B C)
    (fit : Fits n F) (scale : Decomp.AnchorScale w K v)
    (c j : Nat) (large : sourceAdmissionCutoff c j C.leaf≤v)
    (poly : 2*Decomp.hubQuota w K v≤2^(c*(v.log2.log2+1)^j)) :
    (∀ y,hostPinLoad X.hub y≤v) ∧
    (∀ u∈X.hub,v≤(2*Decomp.hubQuota w K v)*u.pins) := by
  obtain ⟨k0,cover,floor⟩ := T.actual_pin_floor crop scale
  have θ0 : 0<C.leaf := by have a := C.term0; have e := C.ε0; grind
  have few := source_admission_from_cutoff c j C.leaf θ0 v _ large poly
  have nV : n≤v := by rw [J.order]; omega
  obtain ⟨cap,lo⟩ := J.source_host_capacity S fit _ _ k0 (Nat.le_trans nV cover) floor few
  exact ⟨cap,fun u m=>Nat.le_trans cover (Nat.mul_le_mul_left _ (lo u m))⟩

/-- The named local threshold simultaneously pays actual admissions and
the specific merge schedule used by the later printed/incoming sample. -/
def nativeAdmissionCutoff (w K : Nat) (C : SColorScale) :=
  max (Decomp.anchorCutoff w K)
    (max (terminalMergeCutoff w K C.ζ)
      (sourceAdmissionCutoff (terminalMergeMultiplier w K) 5 C.leaf))

theorem source_capacity_and_merge {B : NativeBank v g} (S : Tape J B C)
    (fit : Fits n F) (w0 : 0<w) (ζ0 : 0<C.ζ)
    (large : nativeAdmissionCutoff w K C≤v) :
    let z := terminalMergeMultiplier w K*(mergeLogDepth v)^5
    let P := 2*Decomp.hubQuota w K v
    (∀ y,hostPinLoad X.hub y≤v) ∧
    (∀ u∈X.hub,v≤P*u.pins) ∧ P+1≤2^z ∧
    ∃ Z : PocketMerge, 0<C.ζ/8 ∧ Z.loss≤C.ζ/8 ∧
      Z.steps≤z ∧ Z.reach+1≤z ∧ (P:Rat)≤C.ζ/4*((2^Z.steps:Nat):Rat) := by
  have a := Decomp.scale_at_cutoff w K v w0 (Nat.le_trans (Nat.le_max_left ..) large)
  have m : terminalMergeCutoff w K C.ζ≤v :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) large
  have f : sourceAdmissionCutoff (terminalMergeMultiplier w K) 5 C.leaf≤v :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) large
  obtain ⟨Z,δ0,loss,steps,reach,p,round⟩ := terminal_merge_schedule w K C.ζ ζ0 v m
  obtain ⟨host,lower⟩ := J.source_capacity_from_crop S fit a _ _ f (Nat.le_trans (Nat.le_succ _) p)
  exact ⟨host,lower,p,Z,δ0,loss,steps,reach,round⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook
