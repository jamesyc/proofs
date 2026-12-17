module
public import BHPT.AtomDecompAHtrials

@[expose] public section

/-! The trial bounds and pointwise caps hold simultaneously for
every genuine roster source, including the ordinary law and those
whose impossible profiles are filled on a sparse exceptional set. -/
namespace BHPT.AtomPrep.PinMerge.RosterJointBook
open Coins Nibble Binary
variable {v g n a : Nat} {H : List (HubPlacement v g)}
    {b κ M : Rat} {P : LoadProfile v} (L : RosterJointBook H n a b M P)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (k0 : 0<κ) (gap : κ+5*PinFill.base v a M≤b)

include v0 m1 gap in
theorem k_le : κ≤b := by
  have t := PinFill.base0 (A:=a) v0 (show 0≤M by grind)
  grind

include k0 gap in
theorem envelope (s : Option (Fin v)) :
    (L.cutLaw v0 b0 b1 m1 s).Envelope κ M := by
  have m0 : 0≤M := by grind
  have cap := L.exceptional_partner_count s
  have u := PinFill.base_le v0 m0 cap
  have kb := k_le v0 m1 gap
  unfold cutLaw
  split
  next all =>
    constructor
    · intro y
      change κ≤(L.law s).first y ∧ (L.law s).first y≤2-κ
      obtain ⟨l,r,_⟩ := L.marginals s y (all y)
      grind
    · intro y
      change κ≤(L.law s).second y ∧ (L.law s).second y≤2-κ
      obtain ⟨_,_,l,r⟩ := L.marginals s y (all y)
      grind
    intro x y
    exact Rat.le_trans (L.jointSize s x y).2 (by grind)
  exact (L.law s).filled_envelope (L.allowed s) v0 b0 b1 m0 k0
    _ (L.jointSize s) (L.marginals s) (by grind)

include k0 gap in
theorem trials (s : Option (Fin v)) :
    TrialBounds (L.cutLaw v0 b0 b1 m1 s) (EdgeLaw.Envelope.rate v κ M) :=
  (L.envelope v0 b0 b1 m1 k0 gap s).exact_trials v0 m1 k0 (Rat.le_trans (k_le v0 m1 gap) b1)

end BHPT.AtomPrep.PinMerge.RosterJointBook
