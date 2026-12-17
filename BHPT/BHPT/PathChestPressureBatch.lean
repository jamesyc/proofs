module
public import BHPT.PathChestPressureQuota

@[expose] public section

/-! The entire simultaneous side experiment: three observables per
edge, two diagonal totals and eight flip buckets. The pin and dense
rows have separately tunable population denominators. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

def spin8 : List (Bool×Bool×Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem spin8_mem (k : Bool×Bool×Bool) : k∈spin8 := by
  obtain ⟨a,b,c⟩ := k
  cases a <;> cases b <;> cases c <;> decide

structure SensorFits {t : Nat} (N : Nat) (R : Observer t) : Prop where
  max : ∀ a W,R.value a W≤10
  small : R.scale≤(N:Rat)⁻¹
  mass : R.scale*(R.jobs.length:Rat)≤1

theorem inv_nn {x : Rat} (h : 0<x) : 0≤x⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h)

private theorem sensor_fits {N : Nat} (n : 0<N) {x : Rat} (floor : (N:Rat)≤x)
    {t : Nat} (R : Observer t)
    (size : (R.jobs.length:Rat)≤x) (scale : R.scale=x⁻¹)
    (bound : ∀ a W,R.value a W≤10) : SensorFits N R := by
  have n0 : 0<(N:Rat) := Rat.natCast_pos.mpr n
  have x0 : 0<x := by grind only
  have inv_num {y : Rat} (h : y≤x) : x⁻¹*y≤1 := by
    rw [←Rat.inv_mul_cancel _ (Rat.ne_of_gt x0)]
    exact Rat.mul_le_mul_of_nonneg_left h (inv_nn x0)
  refine ⟨bound,?_,by rw [scale]; exact inv_num size⟩
  apply Rat.le_of_mul_le_mul_right _ n0
  rw [scale,Rat.inv_mul_cancel _ (Rat.ne_of_gt n0)]
  exact inv_num floor

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {d U V : Rat} (dd : 0≤d ∧ d≤1) (u0 : 0<U) (v0 : 0<V)

noncomputable def edgeSensors (e : Edge (hostOrder b)) : List (Observer t) :=
  [pinSensor E e U⁻¹ (inv_nn u0),coreSensor E e V⁻¹ (inv_nn v0),
    driftSensor E e V⁻¹ (inv_nn v0) d dd]

noncomputable def allSensors :=
  G.edges.flatMap (edgeSensors E dd u0 v0) ++
    ([false,true].map fun s => diagonalObserver t V⁻¹ (inv_nn v0) s) ++
    (spin8.map fun k => bucketObserver t V⁻¹ (inv_nn v0) k)

theorem all_sensors_size : (allSensors E dd u0 v0).length = 3*G.edges.length+10 := by
  simp only [allSensors,List.length_append,List.length_flatMap,edgeSensors,List.length_cons,
    List.length_nil,List.length_map,DegreeLedger.sum_map_const,spin8]

theorem edge_sensor_mem {e : Edge (hostOrder b)} (he : e∈G.edges) :
    edgeSensors E dd u0 v0 e ⊆ allSensors E dd u0 v0 :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,h⟩))

theorem diagonal_sensor_mem (s : Bool) :
    diagonalObserver t V⁻¹ (inv_nn v0) s ∈ allSensors E dd u0 v0 :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,by cases s <;> decide,rfl⟩))

theorem bucket_sensor_mem (k : Bool×Bool×Bool) :
    bucketObserver t V⁻¹ (inv_nn v0) k ∈ allSensors E dd u0 v0 :=
  List.mem_append_right _ (List.mem_map.mpr ⟨k,spin8_mem k,rfl⟩)

theorem fit_whole_batch {N : Nat} (n : 0<N) (nu : (N:Rat)≤U) (nv : (N:Rat)≤V)
    (small : ∀ e∈G.edges,supportPins E e≤U) (large : (t:Rat)≤V) :
    ∀ R∈allSensors E dd u0 v0,SensorFits N R := by
  intro R h
  rw [allSensors,List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
    simp only [edgeSensors,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact sensor_fits n nu _ (Rat.le_trans (pin_jobs_bound E e) (small e he)) rfl
        (pin_sensor_max E e _ _)
    · exact sensor_fits n nv _ (by simpa only [coreSensor,List.length_finRange]) rfl
        (core_sensor_max E e _ _)
    · exact sensor_fits n nv _ (by simpa only [driftSensor,List.length_finRange]) rfl
        (drift_sensor_max E e _ _ d dd)
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    exact sensor_fits n nv _ (by simpa only [diagonalObserver,List.length_finRange]) rfl
      (diag_sensor_max t s _ _)
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact sensor_fits n nv _ (by simpa only [bucketObserver,List.length_finRange]) rfl
      (bucket_sensor_max t k _ _)

def ReadsSensor (L : CenterLaw) (ε : Rat) (ω : SideBit t → Bool) (R : Observer t) : Prop :=
  -ε < R.actual (oldSides E) (lastSides E) ω - R.predicted (oldSides E) (lastSides E) L ∧
     R.actual (oldSides E) (lastSides E) ω - R.predicted (oldSides E) (lastSides E) L < ε

def pressureCut (K : Nat) (ε : Rat) :=
  rawCutoff K ε (WeightedSplit.exposure (64*10) (64*10) 6)

theorem pressure_sample {N K : Nat} {ε : Rat} (L : CenterLaw)
    (n : 0<N) (nu : (N:Rat)≤U) (nv : (N:Rat)≤V)
    (small : ∀ e∈G.edges,supportPins E e≤U) (large : (t:Rat)≤V)
    (ε0 : 0<ε) (big : pressureCut K ε≤N) (many : 3*G.edges.length+10≤N^K) :
    ∃ ω∈outcomes (DPair.addresses t 7),∀ R∈allSensors E dd u0 v0,
      ReadsSensor E L ε ω R := by
  have ok := fit_whole_batch E dd u0 v0 n nu nv small large
  exact Observer.sample L _ _ N K 10 ε (by decide) ε0 _ big
    (by rw [all_sensors_size]; exact many) (fun R h => (ok R h).max)
    (fun R h => (ok R h).small) (fun R h => (ok R h).mass)

end BHPT.PathCase.StageG
