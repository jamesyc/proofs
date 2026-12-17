module
public import BHPT.PhysicalHubLower
public import BHPT.AtomBulkFinishShorePin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkHubPrice
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    (W : BulkHubPrice H) (A : BulkHubOffer P H)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c) (y : Fin v)
    (nn : ∀ h∈H,0≤W.weight h)

local notation "col" => W.column A.order A.unique D degree tag y

theorem weight_rounded_shores (p q ζ : Rat) (keep : P.keepRate=shoreKeep p q)
    (p0 : 0<p) (p1 : p≤1) (q0 : 0<q) (q1 : q≤1)
    (z : 0≤1+ζ) (scale : P.bank.scale=inflationPair p q ζ) :
    Box ((v:Rat)^2*(col).Estimate P-(1+ζ)*W.masked A y)
      (W.dyadic P.rounds) := by
  have vp := Rat.natCast_pos.mpr A.order
  have vi := Rat.mul_inv_cancel _ (Rat.ne_of_gt vp)
  have step h (m : h∈H) :
      Box ((v:Rat)*(W.weight h*(h.pins:Rat)⁻¹*BulkWire.prediction P (BulkWinner.wire h y tag))-
        (1+ζ)*(if h.site≠y ∧ A.mask h y=true then A.profile h.site y*W.weight h else 0))
        ((v:Rat)*(W.cap/((2^P.rounds:Nat):Rat))) := by
    have hi := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (A.active h m)))
    have k := (show Box (v:Rat) (v:Rat) from ⟨by grind,Rat.le_refl⟩).mul
      ((W.small h m).mul (A.expected_shore h m y tag p q ζ keep p0 p1 q0 q1 z scale))
    simp only [Rat.div_def,Rat.one_mul] at k ⊢
    apply Eq.mp _ k
    congr 1
    unfold targetCredit rosterBase
    split <;> grind
  have h := sum_box H _ _ step
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_map_scale,rat_sum_const] at h
  rw [W.weight_estimate A D degree tag y,masked,dyadic,
    ←Rat.mul_assoc,show (v:Rat)^2*(v:Rat)⁻¹=(v:Rat) by grind]
  rw [show (v:Rat)*(H.length:Rat)*(W.cap/((2^P.rounds:Nat):Rat))=
    (H.length:Rat)*((v:Rat)*(W.cap/((2^P.rounds:Nat):Rat))) by grind]
  exact h

variable (M : BulkSelection A) (b : FrozenHubCopies.SourceWeights H) (link : W.weight=b.rowMass)
    {mask : HubPlacement v g→Fin v→Bool} (same : A.mask=mask)
private theorem weight_tol {q z l f a e g t : Rat}
    (z0 : 0≤z) (cap : q≤l) (loss : q≤f+g)
    (round : (1+z)*f≤a+e)
    (read : a≤(1+2*z)*t) (g0 : 0≤g) (e0 : 0≤e) (l0 : 0≤l) :
    q≤ t+((1+z)*g+e+z*l) := by
  have e₁ := Rat.mul_le_mul_of_nonneg_left loss (show 0≤1+z by grind)
  have e₂ := Rat.mul_le_mul_of_nonneg_left cap z0
  have e₃ := Rat.add_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg (show 0≤1+z by grind) g0) e0) (Rat.mul_nonneg z0 l0)
  have e₄ := Rat.mul_nonneg z0 e₃
  apply Rat.le_of_mul_le_mul_right _ (show 0<1+2*z by grind)
  grind only

include link in
theorem weighted_shore_lower {L G E I δ e : Rat}
    (L0 : 0≤L) (G0 : 0≤G) (E0 : 0≤E) (I0 : 0≤I)
    (profile : ∀ x y,Box (A.profile x y) G)
    (bounds : ∀ h∈H,Box (W.weight h) L)
    (cost : (v:Rat)⁻¹*(A.price*(H.map W.weight).sum)≤E)
    (upper : G*(H.map W.weight).sum≤I)
    (z0 : 0≤M.ζ) (δ0 : 0≤δ) (e0 : 0≤e)
    (read : (col).Read P M.d M.k M.ω M.σ δ e) :
    W.face A y ≤ (v:Rat)*(M.namedStock same).fixedDrift b y+
      W.collateral A D y M L G E I δ e := by
  have nn : ∀ h∈H,0≤W.weight h := by rw [link]; exact b.row_mass_nonneg
  have cap := Rat.le_trans (W.weight_cap A y nn profile) upper
  have pres := Rat.le_trans (W.cost A D degree tag y nn) cost
  have cmp := (read.weaken (rat_add_le Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_right pres e0))).1
  have loss := (W.weight_guard A D degree y M L0 G0 profile bounds).2
  have round := (W.weight_rounded_shores A D degree tag y M.p M.q M.ζ M.keep M.p0 M.p1 M.q0 M.q1 M.z M.scale).1
  have v2 : 0≤(v:Rat)^2 := Rat.pow_nonneg Rat.natCast_nonneg
  have err := Rat.mul_le_mul_of_nonneg_left cmp v2
  have obs := W.observed_inverse A D degree tag y M b link same
  have fee0 : 0≤BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D G y :=
    Rat.mul_nonneg G0 Rat.natCast_nonneg
  have mesh0 : 0≤W.dyadic P.rounds := Rat.mul_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    (Rat.mul_nonneg W.cap0 (Rat.le_of_lt
      (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2))))))
  exact weight_tol (f:=W.masked A y) z0 cap (by grind only)
    (by grind only) obs (Rat.mul_nonneg L0 fee0)
    (Rat.add_nonneg (Rat.mul_nonneg v2 (Rat.add_nonneg
      (Rat.mul_nonneg (by decide) δ0) (Rat.mul_nonneg E0 e0))) mesh0) I0

end BHPT.AtomPrep.PinMerge.BulkHubPrice
