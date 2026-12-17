module
public import BHPT.PathChestPressureRead
public import BHPT.PathChestPressureLaw

@[expose] public section

/-! Fixed-graph measurements for the whole E pressure family. A pin
row only inspects requests using this physical edge's old endpoints.
Core and signed adjacency rows use the full roster. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  (e : Edge (hostOrder b))

def oldSides (a : Fin t) := E.side (E.start a)
def lastSides (a : Fin t) := E.side (E.stop a)

def pairedRead (f : RoleFrame → Rat) (a : Fin t) : Rat :=
  f (frameAt E a e.low e.high) + f (frameAt E a e.high e.low)

noncomputable def supportPins := ((List.finRange t).map (pairedRead E e rawPins)).sum
noncomputable def supportCore :=
  ((List.finRange t).map fun a => tally (frameAt E a e.low e.high).bothFree).sum
noncomputable def supportDrift (d : Rat) :=
  ((List.finRange t).map (pairedRead E e fun r => r.rawDrift d)).sum

open Classical in
noncomputable def pinFlag (a : Fin t) : Bool := decide (0 < pairedRead E e rawPins a)
noncomputable def pinJobs := (List.finRange t).filter (pinFlag E e)

private theorem raw_pins_range (R : RoleFrame) :
    R.rawPins=0 ∧ (∀ W,R.pins W=0) ∨ 1≤R.rawPins := by
  unfold rawPins pins tally
  split <;> split <;> grind only

theorem flag_alternative (i : Fin t) :
    pinFlag E e i=false ∧ pairedRead E e rawPins i=0 ∧ (∀ W,wholeAt E e pins i W=0) ∨
    pinFlag E e i=true ∧ 1≤pairedRead E e rawPins i := by
  have a := raw_pins_range (frameAt E i e.low e.high)
  have c := raw_pins_range (frameAt E i e.high e.low)
  unfold pinFlag pairedRead wholeAt
  rw [decide_eq_true_eq,decide_eq_false_iff_not]
  grind

theorem pin_jobs_bound : ((pinJobs E e).length:Rat) ≤ supportPins E e := by
  have q := rat_sum_map_le (List.finRange t)
     (fun i => if pinFlag E e i then (1:Rat) else 0)
     (pairedRead E e rawPins)
     (fun i _ => by rcases flag_alternative E e i with ⟨h,y,_⟩|⟨h,y⟩ <;> rw [h] <;> grind)
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one] at q
  exact q

variable (scale : Rat) (nonneg : 0≤scale)
include nonneg
noncomputable def pinSensor : Observer t where
  jobs := pinJobs E e
  distinct := (List.nodup_finRange _).filter _
  value := wholeAt E e pins
  nonnegative := fun _ W => Rat.add_nonneg (pins_range _ W).1 (pins_range _ W).1
  scale := scale
  scale0 := nonneg

noncomputable def coreSensor : Observer t where
  jobs := List.finRange t
  distinct := List.nodup_finRange _
  value := wholeAt E e core
  nonnegative := fun _ W => Rat.add_nonneg (core_range _ W).1 (core_range _ W).1
  scale := scale
  scale0 := nonneg

variable (d : Rat) (density : 0≤d ∧ d≤1)
include density
noncomputable def driftSensor : Observer t where
  jobs := List.finRange t
  distinct := List.nodup_finRange _
  value := fun i W => 4 + wholeAt E e (fun f => f.drift d) i W
  nonnegative := by
    intro i W
    have a := drift_range (frameAt E i e.low e.high) density W
    have c := drift_range (frameAt E i e.high e.low) density W
    unfold wholeAt; grind only
  scale := scale
  scale0 := nonneg

omit density in
theorem pin_sensor_max (a : Fin t) (W : SevenWord) : (pinSensor E e scale nonneg).value a W≤10 := by
  have x := pins_range (frameAt E a e.low e.high) W
  have y := pins_range (frameAt E a e.high e.low) W
  simp only [pinSensor,wholeAt]
  grind only

omit density in
theorem core_sensor_max (a : Fin t) (W : SevenWord) : (coreSensor E e scale nonneg).value a W≤10 := by
  have x := core_range (frameAt E a e.low e.high) W
  have y := core_range (frameAt E a e.high e.low) W
  simp only [coreSensor,wholeAt]
  grind only

theorem drift_sensor_max (a : Fin t) (W : SevenWord) :
    (driftSensor E e scale nonneg d density).value a W≤10 := by
  have x := drift_range (frameAt E a e.low e.high) density W
  have y := drift_range (frameAt E a e.high e.low) density W
  simp only [driftSensor,wholeAt]
  grind only

end BHPT.PathCase.StageG
