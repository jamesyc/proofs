module
public import BHPT.TerminalPinRetention
public import BHPT.DegreeLedger

@[expose] public section
namespace BHPT.AtomPrep.PinMerge.BulkHubOffer
open Binary Coins Nibble PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
variable (A : BulkHubOffer P H)
private theorem series_one (m : Nat) : Series (fun _ : Fin m=>1)=m := by
  rw [Orientation.series_map]
  rw [DegreeLedger.sum_map_const,List.length_finRange,Nat.one_mul]

/-- The loss from using only the assigned subset is charged by a
relative factor against the actual full eligible-bank occurrence
count, not against the total number of original hubs. -/
theorem retained_incoming (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (y : Fin v) (ζ : Rat) (_z0 : 0≤ζ)
    (ceiling : ∀ h∈H,((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat)) :
    (H.map (fun h=>BulkWinner.occupied P d k ω h y)).sum≤
      (1+2*ζ)*(A.frozen d k ω quota).fixedDrift (fun _ _=>1) y := by
  let B := A.frozen d k ω quota
  let weight (h : {h // h∈H}) := ((B.fibre h).bank.countP (fun q=>decide ((B.copyName q).tip=y)):Rat)
  have eq (h : {h // h∈H}) :
      BulkWinner.occupied P d k ω h.val y=weight h := by
    rw [BulkWinner.at_tip P d k ω (rosterHome H) A.named]
    unfold weight
    rw [B.fibre_tip_count]
    change indicator ((B.fibre h).bank.any (fun k=>decide ((B.copyName k).tip=y)))=
      (↑(if (B.fibre h).bank.any (fun k=>decide ((B.copyName k).tip=y)) then (1:Nat) else 0):Rat)
    split <;> simp_all [indicator]
  rw [←List.attach_map_val (f:=fun h=>BulkWinner.occupied P d k ω h y) (l:=H),
    List.map_congr_left (fun h _=>eq h)]
  change (H.attach.map weight).sum≤(1+2*ζ)*B.fixedDrift _ _
  unfold FrozenHubCopies.fixedDrift
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h _
  have b := ceiling h.val h.property
  change ((B.fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat) at b
  have pos : 0<((B.fibre h).bank.length:Rat) :=
    Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (A.active h.val h.property) (B.fibre h).enough)
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have q := Rat.mul_le_mul_of_nonneg_right b inv0
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)] at q
  have p := Rat.mul_le_mul_of_nonneg_right q (Rat.natCast_nonneg (a:=(B.fibre h).bank.countP (fun u=>decide ((B.copyName u).tip=y))))
  change weight h≤(1+2*ζ)*((Series (fun _ : Fin h.val.pins=>1):Rat)*weight h*
    ((B.fibre h).bank.length:Rat)⁻¹)
  rw [series_one]
  grind

/-- Lower degree at a fixed host after exact original assignments,
relative to the unmasked ideal profile. Both the role-forecast
debit and the original pin draw debit are counted separately. -/
theorem paid_incoming_lower (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (y : Fin v) (ζ : Rat) (z0 : 0≤ζ) (S L Q E I : Rat)
    (selected : (1+ζ)*A.incomingMasked y-L≤(H.map (fun h=>BulkWinner.occupied P d k ω h y)).sum)
    (shown : A.incomingIdeal y-Q≤A.incomingMasked y)
    (cap : A.incomingIdeal y≤I)
    (pick : (A.frozen d k ω quota).fixedDrift (fun _ _=>1) y-E≤S)
    (ceiling : ∀ h∈H,((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat))
    (fee : 0≤(1+ζ)*Q+L+ζ*I+(1+2*ζ)*E) :
    A.incomingIdeal y-((1+ζ)*Q+L+ζ*I+(1+2*ζ)*E)≤S := by
  have z1 : 0<1+2*ζ := by grind
  have a := A.retained_incoming d k ω quota y ζ z0 ceiling
  have b := Rat.mul_le_mul_of_nonneg_left shown (by grind : 0≤1+ζ)
  have c := Rat.mul_le_mul_of_nonneg_left pick (Rat.le_of_lt z1)
  have f := Rat.mul_le_mul_of_nonneg_left cap z0
  let K := (1+ζ)*Q+L+ζ*I+(1+2*ζ)*E
  have g := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1+2*ζ by grind) fee
  apply Rat.le_of_mul_le_mul_left _ z1
  change (1+2*ζ)*(A.incomingIdeal y-K)≤(1+2*ζ)*S
  grind

end BHPT.AtomPrep.PinMerge.BulkHubOffer
