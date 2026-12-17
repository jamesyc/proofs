module
public import BHPT.PhysicalCaptureScale

@[expose] public section

/-! The set alarm for the very same ordered injection. Because these
masks have subpolynomial width, we may use the true bank-size lower
bound instead of an unregistered assumption on tape means. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState PinMerge PinColor Coins Nibble SmallMenu
variable {v k e g K w Q : Nat} {F : Family g} {U : AtomDecomposition F K}
    {L : Fin g→Nat} (X : U.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (low : ∀ h∈X.hub,v≤Q*h.pins) (few : g≤2*v) (v0 : 0<v)

include low v0 in
theorem screen_fraction (y : Fin v) (h : X.HostHub) :
    (((B.fibre h).bank.countP (fun j=>decide ((B.copyName j).tip=y))):Rat)*
      (((B.fibre h).bank.length:Nat):Rat)⁻¹≤(Q:Rat)/(v:Rat) := by
  have c : v≤Q*(B.fibre h).bank.length := Nat.le_trans (low h.val h.property)
    (Nat.mul_le_mul_left Q (B.fibre h).enough)
  have b0 : 0<(B.fibre h).bank.length := Nat.pos_of_ne_zero (by
    intro u;rw [u,Nat.mul_zero] at c;omega)
  have val := Rat.natCast_pos.mpr b0
  have vp := Rat.natCast_pos.mpr v0
  have t := Rat.natCast_le_natCast.mpr c
  rw [Rat.natCast_mul] at t
  rw [B.fibre_tip_count]
  apply Rat.le_of_mul_le_mul_right _ val
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt val),Rat.mul_one]
  apply Rat.le_of_mul_le_mul_right _ vp
  rw [Rat.mul_assoc ((Q:Rat)/(v:Rat)),Rat.mul_comm ((B.fibre h).bank.length:Rat) (v:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt vp)]
  split <;> simp only [Rat.natCast_ofNat,Rat.one_mul,Rat.zero_mul] <;> grind only

include low v0 few in
theorem screen_fixed_drift {b : ChargeRow F} (fee : U.Modest b (24*v)) (y : Fin v) :
    B.fixedDrift (X.pinRow b) y≤(48:Rat)*(v:Rat)*(Q:Rat) := by
  unfold FrozenHubCopies.fixedDrift
  apply Rat.le_trans (b:= (X.hub.attach.map fun h =>
    (Q:Rat)/(v:Rat)*(Series (X.pinRow b h):Rat)).sum)
  · apply rat_sum_map_le
    intro h _
    rw [Rat.mul_assoc,Rat.mul_comm ((Q:Rat)/(v:Rat))] <;>
      exact Rat.mul_le_mul_of_nonneg_left (X.screen_fraction B low v0 y h) Rat.natCast_nonneg
  rw [rat_sum_map_scale]
  have s := Rat.natCast_le_natCast.mpr (Nat.le_trans (X.pin_total fee)
    (Nat.mul_le_mul_right (24*v) few))
  unfold hubSum at s
  simp only [cast_sum_nat,List.map_map,Function.comp_def,Rat.natCast_mul,Rat.natCast_ofNat] at s
  have vp := Rat.natCast_pos.mpr v0
  have t : 0≤(Q:Rat)/(v:Rat) := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left s t)
  have a := Rat.div_mul_cancel (a:=(Q:Rat)) (Rat.ne_of_gt vp)
  rw [show (Q:Rat)/(v:Rat)*(2*(v:Rat)*(24*(v:Rat)))=48*(v:Rat)*((Q:Rat)/(v:Rat)*(v:Rat)) by grind only,a]
  exact Rat.le_refl

variable (cost : U.Costed w v L) (fit : ∀ i,(F i).order≤v) (mesh : 4*k*Q≤blockSize v e)

include low few v0 cost fit mesh in
theorem screen_credit (t : Ticket v k) :
    4*screenStep v*((t.val.2.map (B.fixedDrift (X.pinRow (U.tariff t.val.1)))).sum)+1≤
      (screenBase v e:Rat) := by
  have fee := row_mass t cost X.valid.no_hub fit
  have d := rat_sum_map_le t.val.2 _ (fun _=>48*(v:Rat)*(Q:Rat))
    (fun y _=>X.screen_fixed_drift B low few v0 fee y)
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

noncomputable def maskPinAlarm (t : Ticket v k) : PinSample.Alarm B.stock where
  signal q := decide (screenLimit v e≤PinSample.fibreSum
    ((B.setScores (X.pinRow (U.tariff t.val.1)) t.val.2).map Prod.snd) q)
  cost := screenFee v e
  rare := by
    let f := X.pinRow (U.tariff t.val.1)
    let S := B.setScores f t.val.2
    obtain ⟨s0,rise,sc⟩ := screen_step v0
    have bound : ∀ a∈S,∀ W,a.1.Legal W→(a.2 W:Rat)*screenStep v≤1/2 := by
      intro a h W _
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      have hi := B.weighted_value_width z (f z) (FrozenHubCopies.fixedSetValue t.val.2) 1 W
        (fun _=>by unfold FrozenHubCopies.fixedSetValue;split <;> omega)
      rw [Nat.one_mul] at hi
      exact sc _ (Nat.le_trans hi (X.pin_width (row_mass t cost X.valid.no_hub fit) z))
    have a := PinSample.joint_dyadic_tail S _ s0 (screenBase v e) (48*v) (screenBits v e)
      (screenLimit v e) bound (by
        rw [B.set_drift_exact _ _ (SmallMenu.nodup (tested.mp t.property).2)]
        exact X.screen_credit B low few v0 cost fit mesh t)
      (by rw [rise];exact Rat.le_refl) (Nat.le_refl _)
    rw [B.set_stock] at a
    exact screen_rare a

noncomputable def maskPinAlarms : List (PinSample.Alarm B.stock) :=
  (tests v k).attach.map (X.maskPinAlarm B low few v0 cost fit mesh)

local notation "alarms" => X.maskPinAlarms B low few v0 cost fit mesh

theorem mask_pin_cost (h : Screen v k e) :
    ((alarms).map PinSample.Alarm.cost).sum<1/64 := by
  rw [maskPinAlarms,List.map_map]
  change ((tests v k).attach.map fun _=>screenFee v e).sum<1/64
  rw [rat_sum_const]
  exact h.fee

theorem mask_pin_pass {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (pass : ∀ a∈alarms,a.signal q=false) :
    ∀ t∈tests v k,X.pinPaid (B.allocation paid) (U.tariff t.1) t.2≤screenLimit v e := by
  intro t ht
  have a := pass _ (List.mem_map.mpr ⟨⟨t,ht⟩,List.mem_attach _ _,rfl⟩)
  have m : PinSample.fibreSum ((B.setScores (X.pinRow (U.tariff t.1)) t.2).map Prod.snd) q <
      screenLimit v e := Nat.lt_of_not_ge (of_decide_eq_false a)
  rw [B.real_set_score paid] at m
  exact Nat.le_of_lt m

end BHPT.AtomPrep.AtomDecomposition.Scaffold
