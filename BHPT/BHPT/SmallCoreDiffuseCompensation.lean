module
public import BHPT.SmallCoreDiffuseBalance
public import BHPT.SmallCoreActualSampleTilt

@[expose] public section

/-! Feed the measured sample load of the accepted diffuse trace into
the later ordinary placement, in exact rational mean units. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology
open Weighted Weighted.Hybrid.TinyTape
open MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {t ρ : Rat} {C : Prepared F t ρ} {T R : Nat}

def ordinaryBase (E : Ledger F 3) (L : List (Task F 21 3)) (j : Fin 21)
    (x : Fin (cellSize b j)) : Rat :=
  sampleAdjust 1 E L 1 j x

theorem actual_sample_cap (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (tr : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (t0 : 0<t) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (x : Fin b) :
    (E.usage 1 x:Rat)≤(11:Rat)/1000*t := by
  have act (s : Task F 21 3) (sm : s∈A.tasks) : SampleBankRule t T R s := by
    obtain ⟨i,u,um,rfl⟩ := (A.task_iff _).mp sm
    have uc := (A.prefix_core _ _ um).1
    have ec := (F i).core_edge_count uc
    have cc := coreCap i
    have dCap : (F i).coreGraph.degree u≤T :=
      Nat.le_trans (List.length_filter_le _ _) (by omega)
    have w := tip i u uc
    have fee := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt t0)
    have wCap : (tipCount (F i) u:Rat)≤t/1000 := by grind
    exact sampleTask_rule t t0 T R T0 (A.read i u) (A.root i) u _ dCap wCap
  exact (SampleBank.actual_guard_cap tr t (Rat.le_of_lt t0) T R act
    (samplePressure_start t (Rat.le_of_lt t0) T R) x).1

/-- The raw mean here is not rounded or divided by a guessed natural
scale. The exact zero sum and range use the observed placement bank,
including zero contributions of every interleaved bad task. -/
theorem actual_compensation (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (tr : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (shape : Q.poolOf=label) (large : 462≤b)
    (t0 : 0<t) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (j : Fin 21) :
    rowMass (List.finRange (cellSize b j)) (ordinaryBase E A.tasks j)=0 ∧
    (∀ x, -((11:Rat)/1000*t)≤ordinaryBase E A.tasks j x ∧
       ordinaryBase E A.tasks j x≤(11:Rat)/1000*t) := by
  have q0 := cell_pos b large j
  refine ⟨sample_adjust_zero shape tr 1 1 j q0 (fun _ => rfl),?_⟩
  let L := List.finRange (cellSize b j)
  let y := sampledLoad 1 E 1 j
  let mean := sampledMean 1 A.tasks 1 j
  have y0 (x : Fin (cellSize b j)) : 0≤y x := by
    unfold y sampledLoad
    simpa only [Rat.natCast_ofNat,Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one] using (Rat.natCast_nonneg (a:=E.usage 1 (location b j x)))
  have yUp (x : Fin (cellSize b j)) : y x≤(11:Rat)/1000*t := by
    unfold y sampledLoad
    simpa only [Rat.natCast_ofNat,Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one] using
      A.actual_sample_cap tr t0 T0 ρtiny coreCap tip (location b j x)
  have sum := sample_scale_sum shape tr 1 1 j q0 (fun _ => rfl)
  change rowMass L y=mean*(cellSize b j:Rat) at sum
  have low := rowMass_le L (fun _ => 0) y (fun x _ => y0 x)
  have high := rowMass_le L y (fun _ => (11:Rat)/1000*t) (fun x _ => yUp x)
  rw [rowMass_const,Rat.zero_mul,sum] at low
  rw [rowMass_const,List.length_finRange,sum] at high
  have qpos := Rat.natCast_pos.mpr q0
  have meanLo : 0≤mean := Rat.le_of_mul_le_mul_right (by simpa only [Rat.zero_mul] using low) qpos
  have meanHi := Rat.le_of_mul_le_mul_right high qpos
  intro x
  have xl := y0 x
  have xu := yUp x
  change -((11:Rat)/1000*t)≤y x-mean ∧ y x-mean≤(11:Rat)/1000*t
  grind

/-- Measured sample compensation is already a valid shared tilt for
the subsequent ordinary selector, provided its separate ordinary
weight inventory reaches .92t in every cell. -/
noncomputable def measuredOrdinaryTilt (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (tr : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (shape : Q.poolOf=label) (large : 462≤b)
    (t0 : 0<t) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (μ : Fin 21→Rat) (norm : ∀ j,(92:Rat)/100*t≤μ j) : TiltFamily b :=
  fun j =>
    let h := A.actual_compensation tr shape large t0 T0 ρtiny coreCap tip j
    let μp : 0<μ j := by have a := norm j; have pos := Rat.mul_pos (by decide +kernel : (0:Rat)<92/100) t0; grind
    Tilt.compensated (ordinaryBase E A.tasks j) (μ j) t μp (norm j) h.1 h.2

/-- After adding the already paid sample, the weighted reference of
the later ordinary process has exactly the cell's constant mean. -/
theorem measured_tilt_rejoins (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (tr : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (shape : Q.poolOf=label) (large : 462≤b)
    (t0 : 0<t) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (μ : Fin 21→Rat) (norm : ∀ j,(92:Rat)/100*t≤μ j)
    (j : Fin 21) (x : Fin (cellSize b j)) :
    μ j*(A.measuredOrdinaryTilt tr shape large t0 T0 ρtiny coreCap tip μ norm j).weight x+
      sampledLoad 1 E 1 j x = μ j+sampledMean 1 A.tasks 1 j := by
  have p : 0<μ j := by
    have a := norm j
    have pos := Rat.mul_pos (by decide +kernel : (0:Rat)<92/100) t0
    grind
  change μ j*(1-ordinaryBase E A.tasks j x/μ j)+sampledLoad 1 E 1 j x =
    μ j+sampledMean 1 A.tasks 1 j
  have cancel := Rat.div_mul_cancel (a:=ordinaryBase E A.tasks j x) (Rat.ne_of_gt p)
  unfold ordinaryBase sampleAdjust at *
  grind

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
