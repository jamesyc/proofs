module
public import BHPT.PathChestPressureSensors

@[expose] public section

/-! The unconditioned means and actual outcomes of all three sensors.
The drift row is shifted by four per job to be nonnegative; this
shift is exact and vanishes in the final discrepancy. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  (e : Edge (hostOrder b))
  {fm fp : Rat} (hm : 123/100≤fm ∧ fm≤127/100) (hp : 123/100≤fp ∧ fp≤127/100)

theorem pins_both (L : CenterLaw) (a : Fin t) :
    bitMean L (oldSides E a) (lastSides E a) (wholeAt E e pins a) =
      (1/2) * pairedRead E e rawPins a := by
  unfold wholeAt pairedRead
  rw [bit_mean_add,pins_mean,pins_mean]
  grind only

theorem drift_both (L : CenterLaw) (d : Rat) (a : Fin t) :
    bitMean L (oldSides E a) (lastSides E a) (fun W => 4 + wholeAt E e (fun r => r.drift d) a W) =
      4 + (1/4) * pairedRead E e (fun r => r.rawDrift d) a := by
  unfold wholeAt pairedRead
  rw [bit_mean_add,bit_mean_const,bit_mean_add,drift_mean,drift_mean]
  grind only

include hm hp in
theorem core_both (a : Fin t) :
    bitMean (CenterLaw.ofDemand fm fp hm hp) (oldSides E a) (lastSides E a)
      (wholeAt E e core a) =
      coreRate fm fp (bankTag E.side e) * tally (frameAt E a e.low e.high).bothFree := by
  have eq : (frameAt E a e.low e.high).bothFree ↔ (frameAt E a e.high e.low).bothFree :=
    and_comm
  have same : wholeAt E e core a =
      fun W => tally (frameAt E a e.low e.high).bothFree * innerAll (E.side e.low) (E.side e.high) W := by
    funext W
    unfold wholeAt core innerAll
    rw [←eq,Rat.mul_add]
    rfl
  rw [same,bit_mean_scale,core_sym_mean]
  exact Rat.mul_comm _ _

def sampleTape (ω : SideBit t → Bool) :=
  fromSample (oldSides E) (lastSides E) (fun a => (E.origin a).1) ω

variable (scale : Rat) (nonneg : 0≤scale) (ω : SideBit t → Bool)

theorem pins_actual :
    (pinSensor E e scale nonneg).actual (oldSides E) (lastSides E) ω =
      scale * perWords E e pins (sampleTape E ω).word := by
  simp only [Observer.actual,pinSensor,pinJobs,sum_filter_as_ite,perWords]
  apply congrArg (scale * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rcases flag_alternative E e i with ⟨h,_,u⟩|⟨h,_⟩
  · simp [h,u]
  · rw [h]; rfl

theorem pins_predicted (L : CenterLaw) :
    (pinSensor E e scale nonneg).predicted (oldSides E) (lastSides E) L =
      scale * ((1/2) * supportPins E e) := by
  change scale * ((pinJobs E e).map (fun i =>
    bitMean L (oldSides E i) (lastSides E i) (wholeAt E e pins i))).sum = _
  simp only [pinJobs,pins_both,sum_filter_as_ite,supportPins]
  apply congrArg (scale * ·)
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rcases flag_alternative E e i with ⟨h,y,_⟩|⟨h,_⟩
  · rw [h,y,Rat.mul_zero]; rfl
  · rw [h]; rfl

theorem core_actual :
    (coreSensor E e scale nonneg).actual (oldSides E) (lastSides E) ω =
      scale * perWords E e core (sampleTape E ω).word := rfl

theorem core_predicted :
    (coreSensor E e scale nonneg).predicted (oldSides E) (lastSides E) (CenterLaw.ofDemand fm fp hm hp) =
      scale * (coreRate fm fp (bankTag E.side e) * supportCore E e) := by
  change scale * ((List.finRange t).map (fun i =>
    bitMean (CenterLaw.ofDemand fm fp hm hp) (oldSides E i) (lastSides E i) (wholeAt E e core i))).sum = _
  simp only [core_both,rat_sum_map_scale,supportCore]

variable (d : Rat) (density : 0≤d ∧ d≤1)

theorem drift_actual :
    (driftSensor E e scale nonneg d density).actual (oldSides E) (lastSides E) ω =
      scale * ((t:Rat)*4 + perWords E e (fun r => r.drift d) (sampleTape E ω).word) := by
  simp only [Observer.actual,driftSensor,rat_sum_map_add,rat_sum_const,List.length_finRange]
  rfl

theorem drift_predicted (L : CenterLaw) :
    (driftSensor E e scale nonneg d density).predicted (oldSides E) (lastSides E) L =
      scale * ((t:Rat)*4 + (1/4) * supportDrift E e d) := by
  change scale * ((List.finRange t).map (fun i =>
    bitMean L (oldSides E i) (lastSides E i) (fun W => 4 + wholeAt E e (fun r => r.drift d) i W))).sum = _
  simp only [drift_both,rat_sum_map_add,rat_sum_const,rat_sum_map_scale,List.length_finRange,supportDrift]

end BHPT.PathCase.StageG
