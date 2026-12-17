module
public import BHPT.AtomDecompAJsize

@[expose] public section

/-! Arity, wire separation and column calibration are uniform
in the writer and in the future assignment of its parent word. -/
namespace BHPT.AtomPrep.PinMerge.PinLibrary
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c} (S : PinLibrary P) (K : Nat)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

theorem separated {r : Nat} (enough : r+r≤S.reach) {q} (m : q∈S.columns K A) :
    q.Far (rosterHome S.roster) r := by
  obtain ⟨h,y,first,X,b,f,rfl⟩ := S.every K A m
  apply BulkTip.far
  unfold probe
  apply BulkLink.separated
  intro close
  obtain ⟨walk,steps,short⟩ := close
  exact b.2.2 (S.ground.inside _ y ⟨walk,steps,Nat.le_trans short enough⟩)

theorem arity {q} (m : q∈S.columns K A) : q.arity=2 := by
  obtain ⟨h,y,first,X,b,f,rfl⟩ := S.every K A m
  rfl

theorem amp_mono {n j : Nat} (less : n≤j) : S.amp^n≤S.amp^j := by
  induction less with
  | refl => exact Rat.le_refl
  | @step j _ ih =>
    rw [Rat.pow_succ]
    have a := Rat.mul_le_mul_of_nonneg_left S.one (Rat.pow_nonneg (n:=j) S.amp0)
    rw [Rat.mul_one] at a
    exact Rat.le_trans ih a

theorem height {h y first X} (b : S.gate h y X) (f : S.Price K X) :
    (S.probe K h y first X b f).cap≤S.amp^3*S.floor⁻¹ :=
  Rat.mul_le_mul_of_nonneg_right (S.amp_mono b.1)
    (Rat.le_of_lt (Rat.inv_pos.mpr S.positive))

theorem calibrated (Y M : Nat) (floor : ∀ h∈H,v≤Y*h.pins)
    (limit : (Y:Rat)*(S.amp^3*S.floor⁻¹)≤(M:Rat)) {q} (m : q∈S.columns K A) :
    q.Calibrated M := by
  obtain ⟨h,y,first,X,b,f,rfl⟩ := S.every K A m
  exact (S.probe K _ y first X b f).calibrated _ A.order Y M (floor h.val h.property)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (S.height K b f) Rat.natCast_nonneg) limit)

end BHPT.AtomPrep.PinMerge.PinLibrary
