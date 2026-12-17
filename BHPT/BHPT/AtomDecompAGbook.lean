module
public import BHPT.AtomDecompAGprice

@[expose] public section

/-! First-coordinate distortion for the actual normalized laws of
the roster. The ordinary case really is unchanged. -/
namespace BHPT.AtomPrep.PinMerge.RosterJointBook
open Coins Nibble Binary
variable {v g n a : Nat} {H : List (HubPlacement v g)}
    {b M : Rat} {P : LoadProfile v} (L : RosterJointBook H n a b M P)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)

theorem normal_unchanged :
    (L.cutLaw v0 b0 b1 m1 none).first=(L.law none).first ∧
    (L.cutLaw v0 b0 b1 m1 none).second=(L.law none).second ∧
    (L.cutLaw v0 b0 b1 m1 none).joint=(L.law none).joint :=
  L.cut_law_all v0 b0 b1 m1 none L.normal_all

theorem pin_regular (x : Fin v) (good : ∀ y,L.allowed (some x) y=true) :
    ProfileNear (L.pin.O x) (L.cutLaw v0 b0 b1 m1 (some x)).first 0 := by
  rw [L.regular_pin_matches v0 b0 b1 m1 x good]
  exact ProfileNear.same _

theorem pin_near (x : Fin v) (small : PinFill.base v a M≤1/4) :
    ProfileNear (L.pin.O x) (L.cutLaw v0 b0 b1 m1 (some x)).first (PinFill.cost v a M) := by
  have m0 : 0≤M := by grind
  have cap := L.exceptional_partner_count (some x)
  have u := PinFill.base_le v0 m0 cap
  exact ProfileNear.flip (Rat.le_trans
    (L.cut_law_profile_l1 v0 b0 b1 m1 x (Rat.le_trans u small))
    (PinFill.compare v0 m0 u cap))

end BHPT.AtomPrep.PinMerge.RosterJointBook
