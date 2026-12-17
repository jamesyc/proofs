module
public import BHPT.PathChestPressureBatch

@[expose] public section

/-! Decode a single successful side tape into actual unscaled edge
errors, exact diagonal deficit bounds and lower flip-bucket supplies. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame
variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {d U V fm fp ε : Rat} {ω : SideBit t → Bool}
  {dd : 0≤d ∧ d≤1} {u0 : 0<U} {v0 : 0<V}
  {hm : 123/100≤fm ∧ fm≤127/100} {hp : 123/100≤fp ∧ fp≤127/100}

structure RawPressure (d fm fp pinErr wideErr : Rat) (T : SwitchTape t m) : Prop where
  pins : ∀ e∈G.edges,Near (perWords E e pins T.word) ((1/2) * supportPins E e) pinErr
  core : ∀ e∈G.edges,Near (perWords E e core T.word)
    (coreRate fm fp (bankTag E.side e) * supportCore E e) wideErr
  drift : ∀ e∈G.edges,Near (perWords E e (fun r => r.drift d) T.word)
    ((1/4) * supportDrift E e d) wideErr
  diag : ∀ s,Near ((T.total s:Int):Rat) (expectedQuota E fm fp s) wideErr
  buckets : ∀ k,(t:Rat)/10 ≤ ((T.buckets k).length:Rat) + wideErr

theorem pressure_outcome
    (tests : ∀ R∈allSensors E dd u0 v0,
      ReadsSensor E (CenterLaw.ofDemand fm fp hm hp) ε ω R) :
    RawPressure E d fm fp (ε*U) (ε*V) (sampleTape E ω) := by
  constructor
  · intro e he
    have h := tests (pinSensor E e _ (inv_nn u0)) (edge_sensor_mem E dd u0 v0 he
      (List.mem_cons_self ..))
    unfold ReadsSensor at h
    rw [pins_actual,pins_predicted] at h
    exact Near.from_scaled u0 h
  · intro e he
    have h := tests (coreSensor E e _ (inv_nn v0)) (edge_sensor_mem E dd u0 v0 he
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    unfold ReadsSensor at h
    rw [core_actual,core_predicted] at h
    exact Near.from_scaled v0 h
  · intro e he
    have h := tests (driftSensor E e _ (inv_nn v0) d dd) (edge_sensor_mem E dd u0 v0 he
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    unfold ReadsSensor at h
    rw [drift_actual,drift_predicted] at h
    obtain ⟨v,w⟩ := Near.from_scaled v0 h
    constructor <;> grind only
  · intro s
    have h := tests _ (diagonal_sensor_mem E dd u0 v0 s)
    unfold ReadsSensor at h
    rw [actual_diag _ _ _ _ _ (fun a => (E.origin a).1),diag_predicted] at h
    exact Near.from_scaled v0 h
  · rintro ⟨p,q,r⟩
    have h := tests _ (bucket_sensor_mem E dd u0 v0 (p,q,r))
    unfold ReadsSensor at h
    rw [actual_bucket _ _ _ _ _ (fun a => (E.origin a).1),bucket_predicted] at h
    have hh := (Near.from_scaled v0 h).down
    have l : 1/5≤(CenterLaw.ofDemand fm fp hm hp).pair q r := by
      have g := (rate_bounds fm fp hm hp q r).1
      cases q <;> cases r <;> exact g
    have lb := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a:=t))
    exact Rat.le_trans (by grind only) hh

end BHPT.PathCase.StageG
