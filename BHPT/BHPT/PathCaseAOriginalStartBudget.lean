module
public import BHPT.PathCaseAOriginalChoice

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition
variable {v g K w l : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)

theorem path_initial_budget_from_paid (w0 : 0<w) (wv : w≤v)
    (skel : ∀ y,(X.oldPaid (anchorCharge S.D) [y]:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (b : Nat) (cap : ∀ y,
      PinSample.fibreSum ((B.fixedScores (S.pathLinkWeights X) y).map Prod.snd) q≤loadMultiple b*v)
    (y : Fin v) :
    w*labelMultiplicity (X.initialCharges (B.allocation paid)) y≤(8+loadMultiple b)*v := by
  rw [S.path_initial_charge_exact X B paid y,Nat.add_mul]
  apply Nat.add_le_add _ (cap y)
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  have wp := Rat.natCast_pos.mpr w0
  have h := Rat.mul_le_mul_of_nonneg_left (skel y) (Rat.le_of_lt wp)
  have z := Rat.natCast_le_natCast.mpr wv
  have eq : (w:Rat)*((7/(w:Rat))*(v:Rat)+1)=7*(v:Rat)+(w:Rat) := by
    rw [Rat.mul_add,Rat.mul_one,←Rat.mul_assoc,Rat.mul_comm (w:Rat),Rat.div_mul_cancel (Rat.ne_of_gt wp)]
  rw [eq] at h
  grind only

theorem path_start_from_frame_paid (w0 : 0<w) (wv : w≤v)
    (skel : ∀ y,(X.oldPaid (anchorCharge S.D) [y]:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (b : Nat) (cap : ∀ y,
      PinSample.fibreSum ((B.fixedScores (S.pathLinkWeights X) y).map Prod.snd) q≤loadMultiple b*v)
    (pair hostCap slack : Nat) (radius : X.bound.radius=r)
    (room : (8+loadMultiple b)*v≤w*(hostCap+slack)) :
    (X.chargedAnchors (B.allocation paid) r pair hostCap).ShortReady X.hub r pair hostCap slack := by
  apply X.original_ready_start (B.allocation paid) pair hostCap slack radius
  intro y
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (S.path_initial_budget_from_paid X B paid w0 wv skel b cap y) room) w0

end BHPT.AtomPrep.Parity.Program
