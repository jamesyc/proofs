module
public import BHPT.PhysicalPrimaryIdeal

@[expose] public section

/-! Signed host forecasts at the actual dyadic bank, with each
missing column charged only to its own structural rejection. -/
namespace BHPT.AtomPrep.PinMerge.BulkHubPrice
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    (W : BulkHubPrice H) (A : BulkHubOffer P H)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c) (y : Fin v)
    (nn : ∀ h∈H,0≤W.weight h)

def face := (H.map fun h=>A.profile h.site y*W.weight h).sum

def masked := (H.map fun h=>if h.site≠y ∧ A.mask h y=true then
    A.profile h.site y*W.weight h else 0).sum

local notation "col" => W.column A.order A.unique D degree tag y

theorem weight_estimate : (col).Estimate P =
    (v:Rat)⁻¹*(H.map fun h=> W.weight h*(h.pins:Rat)⁻¹*
      BulkWire.prediction P (BulkWinner.wire h y tag)).sum := by
  unfold BulkColumn.Estimate
  rw [←rat_sum_map_scale]
  conv => rhs; rw [←bulk_map_fin]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let h := H.get i
  change (v:Rat)⁻¹*(W.weight h*(h.pins:Rat)⁻¹)*
    ([BulkWinner.wire h y tag].map (BulkWire.prediction P)).prod=
    (v:Rat)⁻¹*(W.weight h*(h.pins:Rat)⁻¹*BulkWire.prediction P (BulkWinner.wire h y tag))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,Rat.mul_assoc]

def dyadic (t : Nat) := (v:Rat)*(H.length:Rat)*(W.cap/((2^t:Nat):Rat))

theorem weight_rounded (p ζ : Rat) (keep : P.keepRate=fun _=>p) (p0 : 0<p)
    (p1 : p≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ) :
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
      ((W.small h m).mul (A.expected h m y tag p ζ keep p0 p1 z scale))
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

include degree in
theorem weight_guard (M : BulkSelection A) {L G : Rat} (L0 : 0≤L) (G0 : 0≤G)
    (profile : ∀ x y, Box (A.profile x y) G)
    (bounds : ∀ h∈H, Box (W.weight h) L) :
    Box (W.face A y-W.masked A y)
      (L*BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D G y) := by
  let sel := fun h=> !(A.mask h y)
  have step h (hm : h∈H) :
      Box (A.profile h.site y*W.weight h-
          (if h.site≠y ∧ A.mask h y=true then A.profile h.site y*W.weight h else 0))
        (if sel h then G*L else 0) := by
    by_cases live : A.mask h y=true
    · have ne : h.site≠y := by
        intro he
        rw [M.mask] at live
        exact (of_decide_eq_true live) (List.mem_cons.mpr (.inl he.symm))
      rw [ite_eq_left (And.intro ne live)]
      simp only [sel,live,Rat.sub_self,Bool.not_true,Bool.false_eq_true,
        ite_false,Box,Rat.neg_zero,Rat.le_refl,and_self]
    simp only [sel,Bool.eq_false_iff.mpr live,Bool.not_false,Bool.false_eq_true,and_false,
      ite_false,ite_true,show ∀ x:Rat, x-0=x by intros;grind]
    exact (profile _ _).mul (bounds _ hm)
  have h := sum_box H _ _ step
  rw [rat_sum_map_sub,←sum_filter_as_ite,rat_sum_const] at h
  have size := Rat.natCast_le_natCast.mpr
    (PinColumnGuard.omitted_size H M.old M.sk M.Z M.radius D degree y A.unique)
  rw [←M.mask] at size
  apply h.weaken
  unfold BulkHubOffer.incomingGuardFee
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right size (Rat.mul_nonneg G0 L0))
    (by grind)

include nn in
theorem weight_cap {G : Rat} (profile : ∀ x y,Box (A.profile x y) G) :
    W.face A y≤G*(H.map W.weight).sum := by
  rw [face,←rat_sum_map_scale]
  exact rat_sum_map_le H _ _
    (fun h m=>Rat.mul_le_mul_of_nonneg_right (profile h.site y).2 (nn h m))

end BHPT.AtomPrep.PinMerge.BulkHubPrice
