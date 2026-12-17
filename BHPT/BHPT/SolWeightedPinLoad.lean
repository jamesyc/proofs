module
public import BHPT.TerminalPhysicalOldNative
public import BHPT.OldGateNative

@[expose] public section

/-! The old-pin link inventory is charged on the same pre-injection
tapes as ordinary degrees. Each job's new anchor has at most two older
links; use the original plan's excluded-tip budget, not an atom cap. -/
namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble PinSample
open FamilyAnchorState.NativeAnchorRun (loadBits loadMultiple degree_load_bits)
variable {v g K l w c : Nat} {F : Family g} (S : Stage F K w l v)
    (X : S.uncut.Scaffold v)

noncomputable def weightedLink : ChargeRow F := fun i a => w*(S.uncut i).linkDegree a

theorem weighted_link_off : S.uncut.offHubs S.weightedLink := by
  intro i a m
  unfold weightedLink
  rw [(S.uncut_sound i).link_zero (.inr m),Nat.mul_zero]

theorem weighted_link_row (i : Fin g) :
    2*(((S.uncut i).anchors.map (S.weightedLink i)).sum)≤v := by
  have fact := SmallCore.mass_scale (S.uncut i).anchors w (S.uncut i).linkDegree
  rw [show ((S.uncut i).anchors.map (S.weightedLink i)).sum =
      w*((S.uncut i).anchors.map (S.uncut i).linkDegree).sum from fact,
    (S.uncut_sound i).link_sum]
  have q := (S.uncut_sound i).link_bound
  have p := Nat.mul_le_mul_left (4*w) q
  have e := (S.priced i).excludedTips
  change 4*w*(2*(S.uncut i).skeleton.length+2*(S.uncut i).newOrder.length)≤v at e
  rw [Nat.mul_add] at e
  have t : 4*w*(2*(S.uncut i).newOrder.length)≤v := by omega
  rw [show 2*(w*(2*(S.uncut i).linkCount))=4*w*(S.uncut i).linkCount by
    change 2*(w*(2*(S.uncut i).linkCount))=(2*2)*w*(S.uncut i).linkCount
    ac_rfl]
  exact Nat.le_trans p t

theorem weighted_link_modest : S.uncut.Modest S.weightedLink (v/2) :=
  ⟨S.weighted_link_off,fun i => (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    (by rw [Nat.mul_comm]; exact S.weighted_link_row i)⟩

theorem weighted_hub_budget (guests : g≤2*v) : X.hubSum S.weightedLink≤v*v := by
  have r := X.pin_total S.weighted_link_modest
  have p := Nat.mul_le_mul_right (v/2) guests
  have q := Nat.mul_le_mul_right v (Nat.div_mul_le_self v 2)
  rw [Nat.mul_comm (2*v), ←Nat.mul_assoc, Nat.mul_comm (v/2) 2] at p
  rw [Nat.mul_comm 2 (v/2)] at p
  exact Nat.le_trans r (Nat.le_trans p q)

noncomputable def weightedLinkPins : FrozenHubCopies.SourceWeights X.hub :=
  X.pinRow S.weightedLink

theorem weighted_pin_peak (h : X.HostHub) (j : Fin h.val.pins) :
    S.weightedLinkPins X h j≤w*topCut w K v := by
  unfold weightedLinkPins Scaffold.pinRow sitePrice weightedLink
  apply Nat.mul_le_mul_left
  apply Nat.le_trans ((S.uncut_sound _).link_degree_le _)
  apply S.uncut_cap
  have pin := X.pin_site_original h j
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp pin
  intro h
  exact ((S.uncut_sound _).pinsExact _ _ |>.mp m).2.1 ((S.uncut_sound _).hubsInside h)

theorem weighted_pin_width (big : 16≤v.log2) (sc : AnchorScale w K v)
    (hw : w≤(max 2 v.log2)^2) :
    ∀ h j,S.weightedLinkPins X h j≤v/loadBits v := by
  obtain ⟨p,_,_⟩ := degree_load_bits big
  have mx : max 2 v.log2=v.log2 := Nat.max_eq_right (by omega)
  have logbit : loadBits v≤v.log2^2 := by
    unfold loadBits
    have h := Nat.mul_le_mul_right v.log2 (show 2≤v.log2 by omega)
    rw [Nat.pow_two,Nat.mul_comm v.log2] 
    omega
  have bits : w*loadBits v≤logPower v := by
    rw [logPower,mx]
    rw [mx] at hw
    have u := Nat.mul_le_mul hw logbit
    rw [←Nat.pow_add] at u
    exact Nat.le_trans u (Nat.pow_le_pow_right (by omega) (by decide : 2+2≤10))
  intro h j
  apply Nat.le_trans (S.weighted_pin_peak X h j)
  apply (Nat.le_div_iff_mul_le p).mpr
  calc
    w*topCut w K v*loadBits v = topCut w K v*(w*loadBits v) := by ac_rfl
    _ ≤ topCut w K v*logPower v := Nat.mul_le_mul_left _ bits
    _ ≤ v := sc.sparse
theorem weightedLinkPins_mass (guests : g≤2*v) :
    (X.hub.map (S.weightedLinkPins X).rowMass).sum≤(v:Rat)*(v:Rat) := by
  have a := Rat.natCast_le_natCast.mpr (S.weighted_hub_budget X guests)
  rw [Rat.natCast_mul,Scaffold.hubSum,cast_sum_nat,List.map_map] at a
  rw [←List.attach_map_val]
  apply Rat.le_trans _ a
  apply rat_sum_map_le
  intro h _
  rw [(S.weightedLinkPins X).row_mass h]
  exact Rat.le_refl

theorem weightedLinkPins_box :
    ∀ h∈X.hub,Box ((S.weightedLinkPins X).rowMass h) (1*(v:Rat)) := by
  intro h m
  have a := Rat.natCast_le_natCast.mpr (Nat.le_trans (X.pin_width S.weighted_link_modest ⟨h,m⟩)
    (Nat.div_le_self v 2))
  rw [(S.weightedLinkPins X).row_mass ⟨h,m⟩,Rat.one_mul]
  refine ⟨Rat.le_trans (by have x : 0≤(v:Rat) := Rat.natCast_nonneg;grind)
    Rat.natCast_nonneg,a⟩
variable {P : BulkPaint v g c} (offer : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)

noncomputable def weightedLinkPrice := offer.weightColumn (S.weightedLinkPins X) Q low 1 (by decide)
  (S.weightedLinkPins_box X)

noncomputable def weightedLinkColumns : List (BulkColumn v g c) :=
  (List.finRange v).map fun y =>
    (S.weightedLinkPrice X offer Q low).column offer.order offer.unique D₀ degree tag y

theorem weighted_link_columns_eligible (g₀ h r : Nat) (guests : g≤2*v)
    (size : 2*(D₀+1)*Q≤g₀) (arity : D₀+2≤h) :
    let Y := S.weightedLinkColumns X offer Q low D₀ degree tag
    Y.length=v ∧ (∀ t∈Y,t.Calibrated g₀) ∧
    (∀ t∈Y,t.Far (rosterHome X.hub) r) ∧ (∀ t∈Y,t.arity+1≤h) := by
  intro Y
  have coeff := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_mul] at coeff
  refine ⟨by simp [Y,weightedLinkColumns],?_,?_,?_⟩
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    apply BulkHubPrice.calibrated _ _ _ _ _ _ _ _ guests
    change ((2*(D₀+1):Nat):Rat)*(1*(Q:Rat))≤_
    rwa [Rat.one_mul]
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact (S.weightedLinkPrice X offer Q low).far offer.order offer.unique D₀ degree tag y r
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact arity

private theorem drift_scalar {v c₀ : Nat} {e δ m t : Rat}
    (v0 : 0<v) (m0 : 0≤m) (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (tm : t≤(v:Rat)*(v:Rat)) (mark : 3+2*m≤(c₀:Rat)) :
    (v:Rat)*(3*δ)+(1+e)*(m/(v:Rat)*t)≤(c₀:Rat)*(v:Rat) := by
  have vp := Rat.natCast_pos.mpr v0
  have vl := Rat.le_of_lt vp
  have price := Rat.mul_nonneg m0 (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  have a := Rat.mul_le_mul_of_nonneg_left tm price
  change m/(v:Rat)*t ≤ m/(v:Rat)*((v:Rat)*(v:Rat)) at a
  rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt vp)] at a
  have f := Rat.mul_le_mul_of_nonneg_left a (by grind : 0≤1+e)
  have b := Rat.mul_le_mul_of_nonneg_right mark vl
  have d := Rat.mul_le_mul_of_nonneg_left d1 vl
  have y := Rat.mul_le_mul_of_nonneg_right e1 (Rat.mul_nonneg m0 vl)
  grind

theorem weighted_link_drift (M : BulkSelection offer)
    {mask : HubPlacement v g→Fin v→Bool} (same : offer.mask=mask)
    (guests : g≤2*v) {c₀ : Nat} {e δ : Rat} (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mark : 3+2*(P.bank.scale*offer.upper)≤(c₀:Rat))
    (read : ∀ u∈S.weightedLinkColumns X offer Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e) (y : Fin v) :
    (M.namedStock same).fixedDrift (S.weightedLinkPins X) y≤(c₀:Rat)*(v:Rat) := by
  let V := S.weightedLinkPrice X offer Q low
  have col := read _ (List.mem_map_of_mem (a:=y) (List.mem_finRange _))
  have h := V.pressure_shore offer D₀ degree tag y (S.weightedLinkPins X).row_mass_nonneg
    M.p M.q M.keep M.p1 (Rat.le_of_lt M.q0) M.q1 δ e e0 M.d M.k M.ω M.σ M.quota col
  change (offer.frozen M.d M.k M.ω M.quota).fixedDrift (S.weightedLinkPins X) y≤_
  rw [offer.drift_is_column]
  exact Rat.le_trans h (drift_scalar offer.order
    (Rat.mul_nonneg P.bank.scale_nonneg offer.upper0) e0 e1 d1 (S.weightedLinkPins_mass X guests) mark)

variable (M : BulkSelection offer) {Z : List (Fin v)} {r : Nat}
    (same : offer.mask=X.actualPinPool Z r) (guests : g≤2*v)
    (big : 16≤v.log2) (sc : AnchorScale w K v) (hw : w≤(max 2 v.log2)^2)
    {c₀ : Nat} (c0 : 0<c₀) {e δ : Rat} (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mark : 3+2*(P.bank.scale*offer.upper)≤(c₀:Rat))
    (read : ∀ u∈S.weightedLinkColumns X offer Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e)

noncomputable def weightedLinkMenu : List (Alarm (M.namedStock same).stock) :=
  (M.namedStock same).degreePinMenu (S.weightedLinkPins X) big c0
    (S.weighted_pin_width X big sc hw)
    (S.weighted_link_drift X offer Q low D₀ degree tag M same guests e0 e1 d1 mark read)

theorem weighted_link_alarm_fee :
    ((S.weightedLinkMenu X offer Q low D₀ degree tag M same guests big sc hw c0 e0 e1 d1 mark read).map
      Alarm.cost).sum<1/8 := by
  have p : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
  have x : 16*(v:Rat)<(2:Rat)^loadBits v := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=v)) (by decide : 0<16)
    have eq : 2^loadBits v=16*2^(v.log2+1) := by
      rw [show loadBits v=4+(v.log2+1) by unfold loadBits;omega,Nat.pow_add]
    rw [←eq] at h
    simpa only [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr h
  have mesh : (v:Rat)*(1/(2:Rat)^loadBits v)<1/16 := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
    rw [Rat.mul_assoc (v:Rat),Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  simp only [weightedLinkMenu,FrozenHubCopies.degreePinMenu,List.map_map,Function.comp_def,
    FrozenHubCopies.degreePinAlarm,rat_sum_const,List.length_finRange]
  grind

theorem weighted_link_alarm_pass {q : List (List (M.namedStock same).Copy)}
    (pass : ∀ a∈S.weightedLinkMenu X offer Q low D₀ degree tag M same guests big sc hw c0 e0 e1 d1 mark read,
      a.signal q=false) (y : Fin v) :
    fibreSum (((M.namedStock same).fixedScores (S.weightedLinkPins X) y).map Prod.snd) q
      ≤loadMultiple c₀*v :=
  Nat.le_of_lt ((M.namedStock same).degree_pin_pass (S.weightedLinkPins X) big c0
    (S.weighted_pin_width X big sc hw)
    (S.weighted_link_drift X offer Q low D₀ degree tag M same guests e0 e1 d1 mark read) pass y)

end BHPT.AtomPrep.Decomp.Stage
