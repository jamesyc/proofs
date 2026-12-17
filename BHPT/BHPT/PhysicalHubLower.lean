module
public import BHPT.PhysicalHubForecast

@[expose] public section

/-! Nominal paint and the true, enlarged denominator of the same
ordered bank. The ζ surcharge is against the ideal total, not
against a minimum-bank replacement times the maximum site count. -/
namespace BHPT.AtomPrep.PinMerge.BulkHubPrice
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    (W : BulkHubPrice H) (A : BulkHubOffer P H)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c) (y : Fin v)
    (M : BulkSelection A) (b : FrozenHubCopies.SourceWeights H) (link : W.weight=b.rowMass)
    {mask : HubPlacement v g→Fin v→Bool} (same : A.mask=mask)

local notation "col" => W.column A.order A.unique D degree tag y

include link in
theorem observed_inverse :
    (v:Rat)^2*scoreOf ((col).late P M.d M.k M.ω) M.σ ≤
      (1+2*M.ζ)*((v:Rat)*(M.namedStock same).fixedDrift b y) := by
  subst mask
  have h0 := Rat.natCast_pos.mpr A.order
  have iv := Rat.mul_inv_cancel _ (Rat.ne_of_gt h0)
  rw [W.score,←Rat.mul_assoc,show (v:Rat)^2*(v:Rat)⁻¹=(v:Rat) by grind]
  change _ ≤ (1+2*M.ζ)*((v:Rat)*(A.frozen M.d M.k M.ω M.quota).fixedDrift b y)
  rw [A.drift_is_column,link,show ∀ a b c:Rat,a*(b*c)=b*(a*c) by intros;grind]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt h0)
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h hm
  let m := (nativeHubSelectedCopies P.bank P.rounds M.d M.k M.ω h).length
  have hp : 0<(m:Rat) := by
    unfold m
    rw [native_hub_selected_copies_length]
    exact Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (A.active h hm) (M.quota h hm))
  have x : (h.pins:Rat)⁻¹*(m:Rat)≤1+2*M.ζ := by
    unfold m
    rw [native_hub_selected_copies_length]
    exact M.upper h hm
  have fee := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hp),Rat.mul_one] at fee
  have e := Rat.mul_le_mul_of_nonneg_left fee (Rat.mul_nonneg
    (b.row_mass_nonneg h hm) (BulkWinner.nonnegative P M.d M.k M.ω h y))
  rw [←BulkWinner.at_tip P M.d M.k M.ω (rosterHome H) A.named]
  change _≤ (1+2*M.ζ)*(b.rowMass h*BulkWinner.occupied P M.d M.k M.ω h y*(m:Rat)⁻¹)
  grind only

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

def collateral (L G E I δ e : Rat) :=
  (1+M.ζ)*(L*BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D G y)+
  ((v:Rat)^2*(3*δ+E*e)+W.dyadic P.rounds)+M.ζ*I

include link in
theorem weighted_uniform_lower {L G E I δ e : Rat}
    (L0 : 0≤L) (G0 : 0≤G) (E0 : 0≤E) (I0 : 0≤I)
    (profile : ∀ x y,Box (A.profile x y) G)
    (bounds : ∀ h∈H,Box (W.weight h) L)
    (cost : (v:Rat)⁻¹*(A.price*(H.map W.weight).sum)≤E)
    (upper : G*(H.map W.weight).sum≤I)
    (aligned : M.p=M.q) (z0 : 0≤M.ζ) (δ0 : 0≤δ) (e0 : 0≤e)
    (read : (col).Read P M.d M.k M.ω M.σ δ e) :
    W.face A y ≤ (v:Rat)*(M.namedStock same).fixedDrift b y+
      W.collateral A D y M L G E I δ e := by
  have kp : P.keepRate=fun _=>M.p := by
    have p := M.keep
    rw [←aligned] at p
    rw [p]
    funext u
    cases u <;> rfl
  have scale : P.bank.scale=inflation M.p M.ζ := by
    have a := M.scale
    rw [←aligned] at a
    exact a
  have nn : ∀ h∈H,0≤W.weight h := by rw [link]; exact b.row_mass_nonneg
  have cap := Rat.le_trans (W.weight_cap A y nn profile) upper
  have pres := Rat.le_trans (W.cost A D degree tag y nn) cost
  have cmp := (read.weaken (rat_add_le Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_right pres e0))).1
  have loss := (W.weight_guard A D degree y M L0 G0 profile bounds).2
  have round := (W.weight_rounded A D degree tag y M.p M.ζ kp M.p0 M.p1 M.z scale).1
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
