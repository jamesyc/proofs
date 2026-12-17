module
public import BHPT.AtomBulkFinishShorePin

@[expose] public section

/-! # The true signed pin score for a two-rate bank
The quota may exceed the nominal count in a trial. Its replacement
and the loss at the forbidden-neighbor masks are separate costs.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c} {h : HubPlacement v g}

namespace BulkTip
variable (T : BulkTip P h) (pos : 0<h.pins)
variable (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c)
variable {H : List (HubPlacement v g)} (A : BulkHubOffer P H) (m : h∈H)

include m in
theorem expected_error_shore (pA pB ζ : Rat) (keep : P.keepRate=shoreKeep pA pB)
    (a0 : 0<pA) (a1 : pA≤1) (b0 : 0<pB) (b1 : pB≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflationPair pA pB ζ) :
    Box ((T.column pos).Estimate P-(1+ζ)*((h.pins:Rat)⁻¹*(T.expected A)))
      ((v:Rat)*(((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))) := by
  rw [T.forecast]
  unfold expected anchorSum
  rw [←rat_sum_map_scale,←rat_sum_map_scale,←rat_sum_map_sub]
  have q := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))
  have b : Box (h.pins:Rat)⁻¹ (h.pins:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  let L := ((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat))
  have row (y : Fin v) (_ : y∈List.finRange v) :
      Box ((h.pins:Rat)⁻¹*T.weight y*BulkWire.prediction P (BulkWinner.wire h y T.tag)-
        (1+ζ)*((h.pins:Rat)⁻¹*(T.weight y*targetCredit A.mask (rosterBase A.profile) h y))) L := by
    have hit := (b.mul (T.base y)).mul (A.expected_shore h m y T.tag pA pB ζ keep a0 a1 b0 b1 z scale)
    rw [show (h.pins:Rat)⁻¹*T.weight y*BulkWire.prediction P (BulkWinner.wire h y T.tag)-
        (1+ζ)*((h.pins:Rat)⁻¹*(T.weight y*targetCredit A.mask (rosterBase A.profile) h y))=
        (h.pins:Rat)⁻¹*T.weight y*(BulkWire.prediction P (BulkWinner.wire h y T.tag)-
          (1+ζ)*targetCredit A.mask (rosterBase A.profile) h y) by grind]
    exact hit
  have r := sum_box _ _ _ row
  rw [rat_sum_const,List.length_finRange] at r
  exact r

include m in
theorem sample_shore (pA pB ζ : Rat) (keep : P.keepRate=shoreKeep pA pB)
    (a0 : 0<pA) (a1 : pA≤1) (b0 : 0<pB) (b1 : pB≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflationPair pA pB ζ)
    (δ e : Rat) (e0 : 0≤e) (receipt : (T.column pos).Read P d k ω σ δ e) :
    Box ((h.pins:Rat)⁻¹*T.realized d k ω σ-(1+ζ)*((h.pins:Rat)⁻¹*T.expected A))
      ((3*δ+T.cap*(T.arity:Rat)*(P.bank.scale*A.upper)*e)+
        (v:Rat)*(((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))) := by
  have q := T.expected_error_shore pos A m pA pB ζ keep a0 a1 b0 b1 z scale
  have s := Rat.mul_le_mul_of_nonneg_right (T.cost pos A m) e0
  unfold BulkColumn.Read at receipt
  rw [T.live] at receipt
  have r := (receipt.weaken (rat_add_le (Rat.le_refl (a := 3*δ)) s)).add q
  rw [show (h.pins:Rat)⁻¹*T.realized d k ω σ-(T.column pos).Estimate P+
      ((T.column pos).Estimate P-(1+ζ)*((h.pins:Rat)⁻¹*T.expected A))=
      (h.pins:Rat)⁻¹*T.realized d k ω σ-(1+ζ)*((h.pins:Rat)⁻¹*T.expected A) by grind] at r
  exact r


variable (F : Rat) (F0 : 0≤F) (profile : ∀ y,Box (A.profile h.site y) F)

include profile m F0 in
theorem normalize_shore (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c)
    (pA pB ζ : Rat) (keep : P.keepRate=shoreKeep pA pB)
    (a0 : 0<pA) (a1 : pA≤1) (b0 : 0<pB) (b1 : pB≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflationPair pA pB ζ)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (mask : A.mask=actualPinMask H old sk Z r)
    (δ e : Rat) (e0 : 0≤e)
    (receipt : (T.column (A.active h m)).Read P d k ω σ δ e)
    (quota : let W := P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω
      h.pins≤W ∧ (h.pins:Rat)⁻¹*(W:Rat)≤1+2*ζ) :
    let W := (nativeHubSelectedCopies P.bank P.rounds d k ω h).length
    Box ((W:Rat)⁻¹*T.realized d k ω σ - T.aim A)
      (((3*δ+T.cap*(T.arity:Rat)*(P.bank.scale*A.upper)*e)+
        (v:Rat)*(((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))+ζ*(T.cap*F))+
      (guardTargets H old sk Z r h).length*(T.cap*(v:Rat)⁻¹*F)) := by
  dsimp only
  rw [native_hub_selected_copies_length]
  have paid := T.sample_shore (A.active h m) d k ω σ A m pA pB ζ keep a0 a1 b0 b1 z scale δ e e0 receipt
  have replaced := quota_ratio _ _ _ _ _ _ _ (Rat.natCast_pos.mpr (A.active h m))
    (Rat.natCast_le_natCast.mpr quota.1) quota.2 paid (T.target_bound A m F F0 profile)
  have out := replaced.add (T.unguard A m F F0 profile old sk Z r mask)
  rw [show ∀ a b c : Rat,a-b+(b-c)=a-c by intros; grind] at out
  exact out


end BulkTip

namespace BulkLink
variable {H : List (HubPlacement v g)} (L : BulkLink P) (A : BulkHubOffer P H)
    (h : HubPlacement v g) (first : Bool) (f : Fin v→Rat)
    (C : Rat) (c0 : 0≤C) (limit : ∀ y,Box (f y) C)
    (F : Rat) (F0 : 0≤F) (profile : ∀ u,Box (A.profile h.site u) F)


include F0 profile in
theorem normalized_shore (m : h∈H) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (pA pB ζ : Rat) (keep : P.keepRate=shoreKeep pA pB) (a0 : 0<pA) (a1 : pA≤1) (b0 : 0<pB) (b1 : pB≤1)
    (z : 0≤1+ζ) (scale : P.bank.scale=inflationPair pA pB ζ)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (radius : Nat)
    (mask : A.mask=actualPinMask H old sk Z radius)
    (δ e : Rat) (e0 : 0≤e)
    (read : ((L.test h first f C c0 limit).column (A.active h m)).Read P d k ω σ δ e)
    (quota : let W := P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω
      h.pins≤W ∧ (h.pins:Rat)⁻¹*(W:Rat)≤1+2*ζ) :
    let W := (nativeHubSelectedCopies P.bank P.rounds d k ω h).length
    Box ((W:Rat)⁻¹*(anchorSum fun y =>
        (L.cut f y * L.multiplier (BulkGauge.state P d k ω) σ first y) *
          indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
            decide ((P.bank.fiberName (rosterHome H) A.named P.rounds k j).tip=y)))-
      reference A h f)
      (L.toll A h C F ζ e δ (guardTargets H old sk Z radius h).length) := by
  have b := (L.test h first f C c0 limit).normalize_shore A m F F0 profile d k ω σ pA pB ζ keep a0 a1 b0 b1 z
    scale old sk Z radius mask δ e e0 read quota
  dsimp only at b
  rw [L.exact_draw first f C c0 limit A] at b
  have a := b.add (L.omitted A h first f C c0 limit F F0 profile)
  rw [show ∀ x y z : Rat,x-y+(y-z)=x-z by intros; grind] at a
  exact a


end BulkLink
end BHPT.AtomPrep.PinMerge
