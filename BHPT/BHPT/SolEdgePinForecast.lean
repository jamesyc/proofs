module
public import BHPT.EdgePinsForecast
public import BHPT.AtomPinTapeCredit

@[expose] public section

/-! Group the pre-injection physical pin fare by the actual paid hub
fibre. Each coefficient still reads the ordinary slot at the opposite
endpoint and the original guest/source of that pin. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinSample Nibble Coins FamilyAnchorState
variable {g K v r : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v) {Z : List (Fin v)}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))

noncomputable def pinFareMass (b : SourceFare F) (h : X.HostHub) : Rat :=
  ((List.finRange h.val.pins).map fun j => b (X.pinSite h j).1 (X.pinSite h j).2).sum

noncomputable def bankTip (h : X.HostHub) (y : Fin v) : Rat :=
  indicator ((B.fibre h).bank.any fun k => decide ((B.copyName k).tip=y)) *
    ((B.fibre h).bank.length:Rat)⁻¹

private theorem sum_at_tip {β : Type} (L : List β) (p : β → Bool) (b : Rat) :
    (L.map fun k => if p k then b else 0).sum=b*(L.countP p:Rat) := by
  induction L with
  | nil => simp
  | cons k L ih =>
    cases h : p k <;> simp [h,ih,Rat.mul_add] <;> grind

theorem pin_pair_grouped (f : Edge v) (b c : SourceFare F) :
    X.forecast B (tipPair f b c) =
      (X.hub.attach.map fun h => (v:Rat)⁻¹*
        (X.pinFareMass b h*X.bankTip B h f.high+
         X.pinFareMass c h*X.bankTip B h f.low)).sum := by
  unfold forecast
  congr 1
  apply List.map_congr_left
  intro h _
  let slots := List.finRange h.val.pins
  let copies := (B.fibre h).bank
  let q := ((B.fibre h).bank.length:Rat)⁻¹
  let lo := fun (k : B.Copy) => decide ((B.copyName k).tip=f.low)
  let hi := fun (k : B.Copy) => decide ((B.copyName k).tip=f.high)
  let s := fun (j : Fin h.val.pins) => b (X.pinSite h j).1 (X.pinSite h j).2
  let t := fun (j : Fin h.val.pins) => c (X.pinSite h j).1 (X.pinSite h j).2
  have read (j : Fin h.val.pins) (k : B.Copy) :
      tipPair f b c (X.pinSite h j).1 (X.pinSite h j).2 (B.copyName k).tip =
      (v:Rat)⁻¹*((if hi k then s j else 0)+(if lo k then t j else 0)) := by
    simp [tipPair,hi,lo,s,t]
  simp only [read]
  have each (j : Fin h.val.pins) :
      (copies.map (fun k => (v:Rat)⁻¹*
        ((if hi k then s j else 0)+(if lo k then t j else 0)))).sum*q =
      (v:Rat)⁻¹*(s j*X.bankTip B h f.high+t j*X.bankTip B h f.low) := by
    rw [rat_sum_map_scale,rat_sum_map_add,sum_at_tip,sum_at_tip]
    have countHi : copies.countP hi=if copies.any hi then 1 else 0 := B.fibre_tip_count h f.high
    have countLo : copies.countP lo=if copies.any lo then 1 else 0 := B.fibre_tip_count h f.low
    rw [countHi,countLo]
    change (v:Rat)⁻¹*
        (s j*((if copies.any hi then 1 else 0:Nat):Rat)+
         t j*((if copies.any lo then 1 else 0:Nat):Rat))*q =
      (v:Rat)⁻¹*
        (s j*(indicator (copies.any hi)*q)+t j*(indicator (copies.any lo)*q))
    cases copies.any hi <;> cases copies.any lo <;>
      simp [indicator,Rat.add_mul,Rat.mul_assoc]
  change (slots.map (fun j => (copies.map (fun k => (v:Rat)⁻¹*
      ((if hi k then s j else 0)+(if lo k then t j else 0)))).sum*q)).sum=_
  simp only [each]
  rw [rat_sum_map_scale,rat_sum_map_add]
  have commute (w : Fin h.val.pins → Rat) (a : Rat) :
      (slots.map (fun j => w j*a)).sum=(slots.map w).sum*a := by
    simp only [Rat.mul_comm _ a,rat_sum_map_scale]
  rw [commute,commute]
  rfl

end BHPT.AtomPrep.AtomDecomposition.Scaffold
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinSample Nibble Coins FamilyAnchorState PinColor FrozenHubCopies
variable {g K v r c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) {Z : List (Fin v)}
    {P : BulkPaint v g c} {A : BulkHubOffer P X.hub}
    (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)

theorem bank_tip_named (h : X.HostHub) (y : Fin v) :
    X.bankTip (M.namedStock same) h y =
    BulkWinner.occupied P M.d M.k M.ω h.val y *
    ((nativeHubSelectedCopies P.bank P.rounds M.d M.k M.ω h.val).length:Rat)⁻¹ := by
  unfold bankTip
  rw [BulkWinner.at_tip P M.d M.k M.ω (rosterHome X.hub) A.named]
  rfl

variable {home : List (HubPlacement v g)} {d : Nat}
    (Q : BulkGround (rosterHome home) d) (I : BulkInk c) (S : SeatPlan R v)

noncomputable def plainPinMass (h : X.HostHub) (z y : Fin v) : Rat :=
  X.pinFareMass (fun i x => BulkBoard.priceAt R
    (fun a => (v:Rat)*(S.law a).forward z y) i x) h

theorem posted_pin_mass (h : X.HostHub) (z y : Fin v) :
    X.pinFareMass
      (BulkBoard.preAnchorArrivalFare Q P I
        (BulkGauge.state P M.d M.k M.ω) M.σ S y z) h =
    postedSlot P I.ordinarySlot Q (BulkGauge.state P M.d M.k M.ω) M.σ h.val.guest y *
      X.plainPinMass S h z y := by
  simp only [plainPinMass,pinFareMass]
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold BulkBoard.preAnchorArrivalFare
  change postedSlot P I.ordinarySlot Q _ M.σ (X.pinSite h j).1 y * _ =
    postedSlot P I.ordinarySlot Q _ M.σ h.val.guest y * _
  have eq := X.hostHub_guest (X.originalHub h)
  rw [X.original_hub_host] at eq
  exact congrArg (fun i => postedSlot P I.ordinarySlot Q _ M.σ i y *
    BulkBoard.priceAt R (fun a => (v:Rat)*(S.law a).forward z y)
      (X.pinSite h j).1 (X.pinSite h j).2) eq.symm

/-- The frozen stock and every ordinary slot observation refer to the same
protection, matching, and paint tapes. The two orientations exchange the
observed pin host and the posted slot, not either input source. -/
theorem physical_pin_painted (f : Edge v) :
    X.forecast (M.namedStock same)
      (S.pairProbe Q P I (BulkGauge.state P M.d M.k M.ω) M.σ f) =
    (X.hub.attach.map fun h => (v:Rat)⁻¹ *
      ((postedSlot P I.ordinarySlot Q (BulkGauge.state P M.d M.k M.ω) M.σ h.val.guest f.low *
        X.plainPinMass S h f.high f.low) *
          X.bankTip (M.namedStock same) h f.high +
       (postedSlot P I.ordinarySlot Q (BulkGauge.state P M.d M.k M.ω) M.σ h.val.guest f.high *
        X.plainPinMass S h f.low f.high) *
          X.bankTip (M.namedStock same) h f.low)).sum := by
  unfold SeatPlan.pairProbe
  simp only [X.pin_pair_grouped, X.posted_pin_mass M Q I S]


end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} (H' : List (HubPlacement v g))
    {P : BulkPaint v g c}

def oppositeSlotWire (tag : Fin c) (h : HubPlacement v g) (y : Fin v) : BulkWire v g c :=
  .color (guestSlotPort h.guest y) tag

theorem opposite_slot_pair (tag : Fin c) (h : HubPlacement v g) (y : Fin v) :
    (oppositeSlotWire tag h y).pair=(.inr h.guest,.inl y) := by
  change atomPair (literalPort (guestSlotPort h.guest y))=_
  rw [guest_slot_literal]
  rfl

/-- One orientation of the physical pin test, before the random tapes are
drawn. Coefficients can include precommitted masks and inverse densities.
The same guest is the read key for its pin winner and opposite slot. -/
def oppositePinColumn (nd : (H'.map hubKey).Nodup) (D : Nat)
    (degree : ∀ x,(rosterIncidence H' x).length≤D)
    (tag : Fin c) (y z : Fin v) (w : HubPlacement v g→Rat)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ h∈H',Box (w h) cap) :
    BulkColumn v g c where
  count := H'.length
  arity := D+2
  key := fun i => .inr (H'.get i).guest
  coverage := by
    intro L n Y ty
    exact Nat.le_trans (bulk_roster_width H' nd D degree L n Y ty)
      (Nat.mul_le_mul_right _ (by omega))
  wires := fun i => if w (H'.get i)=0 then [] else
    [BulkWinner.wire (H'.get i) z tag,oppositeSlotWire tag (H'.get i) y]
  width := by intro i; split <;> simp
  reads := by
    intro i a mem
    dsimp only at mem
    split at mem
    · exact False.elim (List.not_mem_nil mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · rw [BulkWinner.pair]; exact .inl rfl
    · rw [opposite_slot_pair]; exact .inl rfl
  coeff := fun i => w (H'.get i)
  cap := cap
  cap0 := cap0
  small := fun i => small _ (List.get_mem H' i)

theorem opposite_pin_column_live (nd : (H'.map hubKey).Nodup) (D : Nat)
    (degree : ∀ x,(rosterIncidence H' x).length≤D)
    (tag : Fin c) (y z : Fin v) (w : HubPlacement v g→Rat)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ h∈H',Box (w h) cap)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) :
    scoreOf ((oppositePinColumn H' nd D degree tag y z w cap cap0 small).late P d k ω) σ =
      ((List.finRange H'.length).map fun i =>
        w (H'.get i) *
        (BulkWinner.occupied P d k ω (H'.get i) z *
         BulkSlice.BulkPaintRead (BulkGauge.state P d k ω) σ P
           (guestSlotPort (H'.get i).guest y,tag))).sum := by
  unfold BulkColumn.late
  rw [BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  dsimp only [oppositePinColumn]
  split
  · rename_i h
    simp [h,Rat.zero_mul]
  · simp only [productValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,
      BulkWinner.observed]
    rfl

theorem opposite_pin_column_far (nd : (H'.map hubKey).Nodup) (D : Nat)
    (degree : ∀ x,(rosterIncidence H' x).length≤D)
    (tag : Fin c) (y z : Fin v) (w : HubPlacement v g→Rat)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ h∈H',Box (w h) cap)
    {home : Fin g→Fin v→Prop} {r : Nat}
    (far : ¬Within (hubIncidence home) r (.inl z) (.inl y))
    (clear : ∀ h∈H',w h≠0 → ¬Within (hubIncidence home) r (.inr h.guest) (.inl y)) :
    (oppositePinColumn H' nd D degree tag y z w cap cap0 small).Far home r := by
  intro i
  dsimp only [oppositePinColumn]
  split
  · exact List.Pairwise.nil
  · rename_i h
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_singleton ..⟩
    intro a am
    rw [List.mem_singleton] at am
    rw [am,BulkWire.Separated,BulkWinner.pair,opposite_slot_pair]
    rintro (direct|swapped)
    · exact far direct.2
    · exact clear _ (List.get_mem _ _) h swapped.1

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinSample Nibble Coins FamilyAnchorState PinColor FrozenHubCopies
variable {g K v r c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) {Z : List (Fin v)}
    {P : BulkPaint v g c} {A : BulkHubOffer P X.hub}
    (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    {home : List (HubPlacement v g)} {d : Nat}
    (Q : BulkGround (rosterHome home) d) (I : BulkInk c) (S : SeatPlan R v)

open scoped Classical in
noncomputable def oppositeCoeff (y z : Fin v) (h : HubPlacement v g) : Rat :=
  if m : h ∈ X.hub then
    if Q.common h.guest [y] then
      (v:Rat)⁻¹*(X.plainPinMass S ⟨h,m⟩ z y*(h.pins:Rat)⁻¹)*
        (P.density (guestSlotPort h.guest y,I.ordinarySlot))⁻¹
    else 0
  else 0

theorem opposite_slot_receipt (y z : Fin v) (D₀ : Nat)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ h∈X.hub,Box (X.oppositeCoeff (P:=P) Q I S y z h) cap) :
    scoreOf ((oppositePinColumn X.hub A.unique D₀ degree I.ordinarySlot y z
      (X.oppositeCoeff (P:=P) Q I S y z) cap cap0 small).late P M.d M.k M.ω) M.σ =
      (X.hub.attach.map fun h =>
        (v:Rat)⁻¹*
        ((postedSlot P I.ordinarySlot Q (BulkGauge.state P M.d M.k M.ω) M.σ h.val.guest y *
          X.plainPinMass S h z y) *
         (BulkWinner.occupied P M.d M.k M.ω h.val z*(h.val.pins:Rat)⁻¹))).sum := by
  rw [opposite_pin_column_live]
  rw [bulk_map_fin X.hub (fun h => X.oppositeCoeff (P:=P) Q I S y z h *
    (BulkWinner.occupied P M.d M.k M.ω h z *
      BulkSlice.BulkPaintRead (BulkGauge.state P M.d M.k M.ω) M.σ P
        (guestSlotPort h.guest y,I.ordinarySlot)))]
  rw [←List.attach_map_val]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  classical
  simp only [oppositeCoeff,h.property,dite_true]
  unfold postedSlot
  split
  · unfold slotFactor rawFactor
    rw [Rat.div_def]
    grind
  · simp [Rat.zero_mul,Rat.mul_zero]

/-- Replacing nominal quota by entire fibre count has the specified sign.
In particular, no conditional independence between a selected pin and
the opposite ordinary slot is used. -/
theorem bank_tip_le_quota (h : X.HostHub) (z : Fin v) :
    X.bankTip (M.namedStock same) h z ≤
      BulkWinner.occupied P M.d M.k M.ω h.val z*(h.val.pins:Rat)⁻¹ := by
  let B := M.namedStock same
  let q := ((B.fibre h).bank.length:Rat)
  let p := (h.val.pins:Rat)
  let w := BulkWinner.occupied P M.d M.k M.ω h.val z
  have pq : p≤q := Rat.natCast_le_natCast.mpr (B.fibre h).enough
  have p0 : 0<p := Rat.natCast_pos.mpr (A.active h.val h.property)
  have q0 : 0<q := by grind
  rw [X.bank_tip_named M same]
  change w*q⁻¹≤w*p⁻¹
  apply Rat.le_of_mul_le_mul_right _ q0
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt q0),Rat.mul_one,Rat.mul_assoc]
  have bound := Rat.mul_le_mul_of_nonneg_left pq (Rat.le_of_lt (Rat.inv_pos.mpr p0))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p0)] at bound
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left bound
    (BulkWinner.nonnegative P M.d M.k M.ω h.val z)

variable (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ y z,∀ h∈X.hub,
      Box (X.oppositeCoeff (P:=P) Q I S y z h) cap)

noncomputable def physicalPinColumn (y z : Fin v) :=
  oppositePinColumn X.hub A.unique D₀ degree I.ordinarySlot y z
      (X.oppositeCoeff (P:=P) Q I S y z) cap cap0 (small y z)

private theorem mass_nonneg (b : SourceFare F) (h : X.HostHub)
    (nb : ∀ i x,0≤b i x) : 0≤X.pinFareMass b h := by
  unfold pinFareMass
  have pos := rat_sum_map_le (List.finRange h.val.pins) (fun _ => 0)
    (fun j => b (X.pinSite h j).1 (X.pinSite h j).2) (fun j _ => nb _ _)
  simpa only [rat_sum_const,Rat.mul_zero] using pos

theorem physical_pin_le_receipts (f : Edge v)
    (nonneg : ∀ y z i x,0≤BulkBoard.preAnchorArrivalFare Q P I
      (BulkGauge.state P M.d M.k M.ω) M.σ S y z i x) :
    X.forecast (M.namedStock same)
      (S.pairProbe Q P I (BulkGauge.state P M.d M.k M.ω) M.σ f) ≤
    scoreOf ((X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small f.low f.high).late
      P M.d M.k M.ω) M.σ +
    scoreOf ((X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small f.high f.low).late
      P M.d M.k M.ω) M.σ := by
  unfold physicalPinColumn
  rw [X.physical_pin_painted M same Q I S, X.opposite_slot_receipt M Q I S,
    X.opposite_slot_receipt M Q I S, ←rat_sum_map_add]
  apply rat_sum_map_le
  intro h _
  let fare (y z : Fin v) := postedSlot P I.ordinarySlot Q
    (BulkGauge.state P M.d M.k M.ω) M.σ h.val.guest y * X.plainPinMass S h z y
  have nn (y z : Fin v) : 0≤fare y z := by
    unfold fare
    rw [←X.posted_pin_mass M Q I S h z y]
    exact X.mass_nonneg _ _ (nonneg y z)
  let q (z : Fin v) := BulkWinner.occupied P M.d M.k M.ω h.val z*(h.val.pins:Rat)⁻¹
  let bank (z : Fin v) := X.bankTip (M.namedStock same) h z
  change (v:Rat)⁻¹*(fare f.low f.high*bank f.high+fare f.high f.low*bank f.low)≤
    (v:Rat)⁻¹*(fare f.low f.high*q f.high)+(v:Rat)⁻¹*(fare f.high f.low*q f.low)
  rw [←Rat.mul_add]
  have step (y z : Fin v) : fare y z*bank z≤fare y z*q z :=
    Rat.mul_le_mul_of_nonneg_left (X.bank_tip_le_quota M same h z) (nn y z)
  exact Rat.mul_le_mul_of_nonneg_left (rat_add_le (step f.low f.high) (step f.high f.low))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order)))


theorem physical_pin_column_far (y z : Fin v) {r₀ : Nat} (rad : r₀≤d)
    (far : ¬Within (hubIncidence (rosterHome home)) r₀ (.inl z) (.inl y)) :
    (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small y z).Far
      (rosterHome home) r₀ := by
  exact (opposite_pin_column_far X.hub A.unique D₀ degree I.ordinarySlot y z
    (X.oppositeCoeff (P:=P) Q I S y z) cap cap0 (small y z) far) (by
    intro h m k near
    have live : Q.common h.guest [y] := by
      classical
      by_cases yes : Q.common h.guest [y]
      · exact yes
      · exact False.elim (k (by simp [oppositeCoeff,m,yes]))
    exact live.1 _ (List.mem_cons_self ..) (Q.inside _ _ (radius_widen rad near)))
 
open scoped Classical in
noncomputable def pinCenterWeight (y z : Fin v) (h : X.HostHub) : Rat :=
  if Q.common h.val.guest [y] then
    (v:Rat)⁻¹*(X.plainPinMass S h z y*(h.val.pins:Rat)⁻¹)
  else 0

theorem physical_pin_estimate (y z : Fin v)
    (density : ∀ h∈X.hub,Q.common h.guest [y] →
      P.density (guestSlotPort h.guest y,I.ordinarySlot)≠0) :
    (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small y z).Estimate P =
      (X.hub.attach.map fun h => X.pinCenterWeight Q S y z h *
        BulkWire.prediction P (BulkWinner.wire h.val z I.ordinarySlot)).sum := by
  unfold physicalPinColumn BulkColumn.Estimate
  dsimp only [oppositePinColumn]
  let w := X.oppositeCoeff (P:=P) Q I S y z
  let calcRow (h : HubPlacement v g) :=
    w h * (((if w h=0 then [] else
      [BulkWinner.wire h z I.ordinarySlot,oppositeSlotWire I.ordinarySlot h y]).map
      (BulkWire.prediction P)).prod)
  change (((List.finRange X.hub.length).map fun i => calcRow (X.hub.get i)).sum)=_
  rw [bulk_map_fin X.hub calcRow,←List.attach_map_val]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  have mean : BulkWire.prediction P (oppositeSlotWire I.ordinarySlot h.val y) =
      P.density (guestSlotPort h.val.guest y,I.ordinarySlot) := rfl
  have eq : w h.val * P.density (guestSlotPort h.val.guest y,I.ordinarySlot) =
      X.pinCenterWeight Q S y z h := by
    classical
    simp only [w,oppositeCoeff,pinCenterWeight,h.property,dite_true]
    split
    · rename_i live
      rw [←Rat.mul_assoc, Rat.mul_assoc ((v:Rat)⁻¹), Rat.mul_assoc _ (_⁻¹),
        Rat.inv_mul_cancel _ (density h.val h.property live),Rat.mul_one]
    · exact Rat.zero_mul _
  dsimp only [calcRow]
  split
  · rename_i hz
    rw [hz,Rat.zero_mul] at eq
    rw [←eq,hz,Rat.zero_mul,Rat.zero_mul]
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,mean]
    rw [←eq]
    grind


/-- The exact pre-draw pin center with the actual guard mask. Relating this
sum to the ideal pin slice of the primary job ledger is a separate
deterministic clipping comparison. -/
noncomputable def guardedPinCenter (y z : Fin v) : Rat :=
  (X.hub.attach.map fun h => X.pinCenterWeight Q S y z h *
    ((1+M.ζ)*targetCredit A.mask (rosterBase A.profile) h.val z)).sum

theorem physical_column_guarded (y z : Fin v)
    (density : ∀ h∈X.hub,Q.common h.guest [y] →
      P.density (guestSlotPort h.guest y,I.ordinarySlot)≠0)
    (w0 : ∀ h : X.HostHub,0≤X.pinCenterWeight Q S y z h) :
    Box ((X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small y z).Estimate P -
      X.guardedPinCenter M Q S y z)
      ((X.hub.attach.map fun h => X.pinCenterWeight Q S y z h *
        (1/((2^P.rounds:Nat):Rat))).sum) := by
  rw [X.physical_pin_estimate Q I S D₀ degree cap cap0 small y z density,guardedPinCenter]
  rw [←rat_sum_map_sub]
  apply sum_box
  intro h _
  have ms (a b c : Rat) : a*b-a*c=a*(b-c) := by
    grind
  rw [ms]
  have w := w0 h
  have base : Box (X.pinCenterWeight Q S y z h) (X.pinCenterWeight Q S y z h) :=
    ⟨by grind,Rat.le_refl⟩
  exact base.mul (A.expected_shore h.val h.property z I.ordinarySlot
    M.p M.q M.ζ M.keep M.p0 M.p1 M.q0 M.q1 M.z M.scale)


noncomputable def pinPaintToll (δ e : Rat) (y z : Fin v) : Rat :=
  (3*δ+(X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small y z).cost P * e) +
  (X.hub.attach.map fun h => X.pinCenterWeight Q S y z h *
    (1/((2^P.rounds:Nat):Rat))).sum

/-- Both orientations of the signed estimate (E) through its guarded
center. Each receipt belongs to the original paint sampler. The
nominal-to-actual quota comparison costs nothing on the upper side. -/
theorem physical_pin_guarded_of_receipts (f : Edge v) (δ e : Rat)
    (nonneg : ∀ y z i x,0≤BulkBoard.preAnchorArrivalFare Q P I
      (BulkGauge.state P M.d M.k M.ω) M.σ S y z i x)
    (density : ∀ y h,h∈X.hub→Q.common h.guest [y] →
      P.density (guestSlotPort h.guest y,I.ordinarySlot)≠0)
    (w0 : ∀ y z (h : X.HostHub),0≤X.pinCenterWeight Q S y z h)
    (read₁ : (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small f.low f.high).Read
      P M.d M.k M.ω M.σ δ e)
    (read₂ : (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small f.high f.low).Read
      P M.d M.k M.ω M.σ δ e) :
    X.forecast (M.namedStock same)
      (S.pairProbe Q P I (BulkGauge.state P M.d M.k M.ω) M.σ f) -
      (X.guardedPinCenter M Q S f.low f.high+X.guardedPinCenter M Q S f.high f.low) ≤
      X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small δ e f.low f.high +
      X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small δ e f.high f.low := by
  have measured := X.physical_pin_le_receipts M same Q I S D₀ degree cap cap0 small f nonneg
  have a := (X.physical_column_guarded M Q I S D₀ degree cap cap0 small f.low f.high
    (density _) (w0 _ _)).2
  have b := (X.physical_column_guarded M Q I S D₀ degree cap cap0 small f.high f.low
    (density _) (w0 _ _)).2
  have ma := read₁.2
  have mb := read₂.2
  unfold pinPaintToll
  grind


end BHPT.AtomPrep.AtomDecomposition.Scaffold
