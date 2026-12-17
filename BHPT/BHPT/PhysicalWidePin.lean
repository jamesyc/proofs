module
public import BHPT.PhysicalCaptureRelease
public import BHPT.PhysicalWideTape

@[expose] public section

/-! Linear-width masks at old pins. The post-paint hypothesis below
is exactly the independent per-host bulk read; the injection alarm
covers all sets, including those selected after the anchor run. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState PinMerge PinColor Coins Nibble SmallMenu
variable {v k e g K Q : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (v0 : 0<v) {a : ChargeRow F} (fee : U.Modest a (24*v))
    (drift : ∀ y,B.fixedDrift (X.pinRow a) y≤(Q:Rat)*(v:Rat))
    (mesh : 4*k*Q≤blockSize v e)

include drift v0 mesh in
theorem wide_credit (t : Ticket v k) :
    4*screenStep v*((t.val.2.map (B.fixedDrift (X.pinRow a))).sum)+1≤
      (screenBase v e:Rat) := by
  have strong (y) : B.fixedDrift (X.pinRow a) y≤48*(v:Rat)*(Q:Rat) := by
    have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=Q)) (Rat.natCast_nonneg (a:=v))
    have c := drift y
    grind only
  have d := rat_sum_map_le t.val.2 _ (fun _=>48*(v:Rat)*(Q:Rat))
    (fun y _=>strong y)
  rw [rat_sum_const] at d
  obtain ⟨s,c,_⟩ := screen_step v0
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at c
  have a := Rat.mul_le_mul_of_nonneg_left d (Rat.mul_nonneg (by decide : (0:Rat)≤4) s)
  have y := Rat.natCast_le_natCast.mpr (Nat.le_trans
    (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 4 (small (tested.mp t.property).2))) mesh)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at y
  rw [screenBase,Rat.natCast_add,Rat.natCast_ofNat]
  apply Rat.add_le_add_right.mpr
  apply Rat.le_trans a
  rw [show 4*screenStep v*((t.val.2.length:Rat)*(48*(v:Rat)*(Q:Rat)))=
    4*(t.val.2.length:Rat)*(Q:Rat)*(48*(v:Rat)*screenStep v) by grind only,c,Rat.mul_one]
  exact y

noncomputable def widePinAlarm (t : Ticket v k) : PinSample.Alarm B.stock where
  signal q := decide (screenLimit v e≤PinSample.fibreSum
    ((B.setScores (X.pinRow a) t.val.2).map Prod.snd) q)
  cost := screenFee v e
  rare := by
    let f := X.pinRow a
    let S := B.setScores f t.val.2
    obtain ⟨s0,rise,sc⟩ := screen_step v0
    have bound : ∀ a∈S,∀ W,a.1.Legal W→(a.2 W:Rat)*screenStep v≤1/2 := by
      intro a h W _
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      have hi := B.weighted_value_width z (f z) (FrozenHubCopies.fixedSetValue t.val.2) 1 W
        (fun _=>by unfold FrozenHubCopies.fixedSetValue;split <;> omega)
      rw [Nat.one_mul] at hi
      exact sc _ (Nat.le_trans hi (X.pin_width fee z))
    have a := PinSample.joint_dyadic_tail S _ s0 (screenBase v e) (48*v) (screenBits v e)
      (screenLimit v e) bound (by
        rw [B.set_drift_exact _ _ (SmallMenu.nodup (tested.mp t.property).2)]
        exact X.wide_credit B v0 drift mesh t)
      (by rw [rise];exact Rat.le_refl) (Nat.le_refl _)
    rw [B.set_stock] at a
    exact screen_rare a

noncomputable def widePinAlarms : List (PinSample.Alarm B.stock) :=
  (tests v k).attach.map (X.widePinAlarm B v0 fee drift mesh)

local notation "alarms" => X.widePinAlarms B v0 fee drift mesh

theorem wide_pin_cost (h : Screen v k e) :
    ((alarms).map PinSample.Alarm.cost).sum<1/64 := by
  rw [widePinAlarms,List.map_map]
  change ((tests v k).attach.map fun _=>screenFee v e).sum<1/64
  rw [rat_sum_const]
  exact h.fee

theorem wide_pin_pass {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (pass : ∀ a∈alarms,a.signal q=false) :
    ∀ t∈tests v k,X.pinPaid (B.allocation paid) a t.2≤screenLimit v e := by
  intro t ht
  have pass₁ := pass _ (List.mem_map.mpr ⟨⟨t,ht⟩,List.mem_attach _ _,rfl⟩)
  have m : PinSample.fibreSum ((B.setScores (X.pinRow a) t.2).map Prod.snd) q <
      screenLimit v e := Nat.lt_of_not_ge (of_decide_eq_false pass₁)
  rw [B.real_set_score paid] at m
  exact Nat.le_of_lt m

theorem wide_old {m : Nat} (cap : ∀ y,X.oldPaid a [y]≤m) (Y : List (Fin v)) :
    X.oldPaid a Y ≤ Y.length*m := by
  induction Y with
  | nil => simp [oldPaid,DegreeLedger.sum_map_const]
  | cons y Y ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans _ (Nat.add_le_add (cap y) ih)
    unfold oldPaid
    rw [←Graph.sum_map_add]
    apply DegreeLedger.sum_map_le
    intro x _
    by_cases e : X.label x.1 x.2=y
    · simp only [List.mem_cons,e,ite_true,true_or]
      exact Nat.le_add_right _ _
    simp only [List.mem_cons,e,false_or]
    exact Nat.le_add_left _ _

end BHPT.AtomPrep.AtomDecomposition.Scaffold
