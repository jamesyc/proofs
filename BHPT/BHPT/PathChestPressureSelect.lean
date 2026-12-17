module
public import BHPT.PathChestPressurePayment

@[expose] public section

/-! Fixed-graph Stage E word selection. Only three statistics measured
*before* any side words are chosen enter the physical count test.
No separately chosen quota tape or independently fitted adjacency
fraction is used. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

structure RawWindow where
  anchors : Rat
  eligible : Rat
  anchorErr : Rat
  eligibleErr : Rat
  hitsErr : Rat

def RawWindow.price (Q : RawWindow) (fm fp pinNoise fullNoise : Rat) (flips : Nat)
    (k : Option Bool) : CountWindow where
  pin := (1/2) * Q.anchors
  core := coreRate fm fp k * Q.eligible
  pinErr := pinNoise + (1/2)*Q.anchorErr
  coreErr := ((flips:Rat)*4 + fullNoise) + coreRate fm fp k*Q.eligibleErr
  driftErr := fullNoise + (1/4)*Q.hitsErr

theorem core_rate_nonneg {fm fp : Rat} (hm : 123/100≤fm ∧ fm≤127/100)
    (hp : 123/100≤fp ∧ fp≤127/100) (k : Option Bool) : 0≤coreRate fm fp k := by
  rcases k with _|(_|_) <;> simp only [coreRate] <;> grind only

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {d U V fm fp p h : Rat} {a c : Int} {r k : Nat}

structure BeforeWords (d : Rat) (Q : RawWindow) : Prop where
  anchors : ∀ e∈G.edges,Near (supportPins E e) Q.anchors Q.anchorErr
  eligible : ∀ e∈G.edges,Near (supportCore E e) Q.eligible Q.eligibleErr
  neighbors : ∀ e∈G.edges,Near (supportDrift E e d) 0 Q.hitsErr

theorem payment_counts (ω : SideBit t → Bool) (R : (sampleTape E ω).Repair a c r k)
    (hm : 123/100≤fm ∧ fm≤127/100) (hp : 123/100≤fp ∧ fp≤127/100)
    {Q : RawWindow} (pre : BeforeWords E d Q)
    (raw : RawPressure E d fm fp p h (sampleTape E ω)) :
    CountTests (writeTape E ω R) d (Q.price fm fp p h r) := by
  constructor
  · intro e he
    rw [pin_role_read]
    change Near (perWords E e pins ((sampleTape E ω).repaired R).word) _ _
    rw [repair_untouched E e R pins pins_flip]
    exact (raw.pins e he).combine ((pre.anchors e he).scale (by decide +kernel : 0≤(1:Rat)/2))
  · intro e he
    rw [core_role_read]
    change Near (perWords E e core ((sampleTape E ω).repaired R).word) _ _
    exact ((core_repair_budget E e R).combine (raw.core e he)).combine
      ((pre.eligible e he).scale (core_rate_nonneg hm hp (bankTag E.side e)))
  · intro e he
    rw [drift_role_read]
    change Near (perWords E e (fun f => f.drift d) ((sampleTape E ω).repaired R).word) _ _
    rw [repair_untouched E e R _ (fun f W => f.drift_flip d W)]
    have g := (pre.neighbors e he).scale (by decide +kernel : 0≤(1:Rat)/4)
    rw [Rat.mul_zero] at g
    exact (raw.drift e he).combine g

/-- The output gives literal equality of every frozen non-word field
needed to transport the three fixed-graph tests or endpoint inventory.
The receiving book's physical debit is not a freely chosen parameter. -/
theorem select_pressure_words {N K : Nat} {ε : Rat}
    (n : 0<N) (nu : (N:Rat)≤U) (nv : (N:Rat)≤V)
    (dd : 0≤d ∧ d≤1) (hm : 123/100≤fm ∧ fm≤127/100) (hp : 123/100≤fp ∧ fp≤127/100)
    {Q : RawWindow} (pre : BeforeWords E d Q)
    (small : Q.anchors+Q.anchorErr≤U) (large : (t:Rat)≤V)
    (ε0 : 0<ε) (big : pressureCut K ε≤N) (many : 3*G.edges.length+10≤N^K)
    (D : Bool → Int) (exactMean : ∀ s,expectedQuota E fm fp s=(D s:Rat))
    (parity : (D false + D true)%2=(E.debit false + E.debit true)%2)
    (budget : ε*V+1 ≤ (r:Rat)) (supply : (r:Rat)+ε*V < (t:Rat)/10) :
    ∃ J : EBook I G t, J.origin=E.origin ∧ J.side=E.side ∧ J.free=E.free ∧
      (∀ s,J.debit s=D s) ∧ CountTests J d (Q.price fm fp (ε*U) (ε*V) r) := by
  have n0 := Rat.natCast_pos.mpr n
  have u : 0<U := by grind only
  have v : 0<V := by grind only
  have size (e : Edge (hostOrder b)) (he : e∈G.edges) :=
    Rat.le_trans (pre.anchors e he).up small
  obtain ⟨ω,_,measured⟩ := pressure_sample E dd u v (CenterLaw.ofDemand fm fp hm hp) n
    nu nv size large ε0 big many
  have raw := pressure_outcome E measured
  obtain ⟨R⟩ := pay_sensor_quotas E ω raw D exactMean parity budget supply
  exact ⟨writeTape E ω R,rfl,rfl,rfl,write_debit E ω D R,payment_counts E ω R hm hp pre raw⟩

end BHPT.PathCase.StageG
