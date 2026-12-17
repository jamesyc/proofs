module
public import BHPT.AtomDecompAEsize

@[expose] public section

/-! The only possible edge wire has two genuinely different
label names and is separated from the pin wire by the common gate.
A long prescription word still pays at most one such edge. -/
namespace BHPT.AtomPrep.PinMerge.PinSurvey
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {P : BulkPaint v g c} {R : D.Expansion} (S : PinSurvey R P)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

theorem separated {r : Nat} (enough : r+r≤S.reach) {q} (m : q∈S.columns A) :
    q.Far (rosterHome S.roster) r := by
  obtain ⟨h,a,y,first,X,b,rfl⟩ := S.every A m
  apply BulkTip.far
  unfold probe
  apply BulkLink.separated
  intro close
  obtain ⟨walk,steps,short⟩ := close
  exact b.2.2.2 (S.ground.inside _ y ⟨walk,steps,Nat.le_trans short enough⟩)

theorem arity {q} (m : q∈S.columns A) : q.arity=2 := by
  obtain ⟨h,a,y,first,X,b,rfl⟩ := S.every A m
  rfl

theorem amp_mono {n j : Nat} (less : n≤j) : S.amp^n≤S.amp^j := by
  induction less with
  | refl => exact Rat.le_refl
  | @step j _ ih =>
    rw [Rat.pow_succ]
    have a := Rat.mul_le_mul_of_nonneg_left S.one (Rat.pow_nonneg (n:=j) S.amp0)
    rw [Rat.mul_one] at a
    exact Rat.le_trans ih a

theorem height {h a y first X} (b : S.gate h a y X) :
    (S.probe h a y first X b).cap≤S.amp^3*S.floor⁻¹ :=
  Rat.mul_le_mul_of_nonneg_right (S.amp_mono b.2.1)
    (Rat.le_of_lt (Rat.inv_pos.mpr S.positive))

theorem calibrated (Y M : Nat) (floor : ∀ h∈H,v≤Y*h.pins)
    (limit : (Y:Rat)*(S.amp^3*S.floor⁻¹)≤(M:Rat)) {q} (m : q∈S.columns A) :
    q.Calibrated M := by
  obtain ⟨h,a,y,first,X,b,rfl⟩ := S.every A m
  exact (S.probe _ a y first X b).calibrated _ A.order Y M (floor h.val h.property)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (S.height b) Rat.natCast_nonneg) limit)

end BHPT.AtomPrep.PinMerge.PinSurvey
