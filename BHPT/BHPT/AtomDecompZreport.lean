module
public import BHPT.AtomDecompZpost
public import BHPT.AtomDecompZscore
public import BHPT.AtomBulkFinishAccess

@[expose] public section

/-! Primary ports of the concrete signed report. No secondary atom
is counted in this input; a zero-width or already suppressed row
requires no pin-bank query. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g→Nat}
    {B : BulkBoard R v c} (T : BulkReport B i)
    {H : List (HubPlacement v g)} {A : BulkHubOffer B.paint H}
    (M : BulkSelection A) (h : {h // h∈H})
    (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (P δ e ε : Rat)

def entryRead (a : Fin D.jobs.length) (x : B.Idx a) : Prop :=
  T.width a x≠0 → (T.item a x).live (R.ExceptionalPrimary a) →
    0<(B.job a).fixed → (T.item a x).past (B.prior a) →
      (T.item a x).Evidence B.supply B.bank.probability M h
        (Rat.le_trans (by decide) B.window.constant) B.rate P δ e ε

def PinRead (z : Fin (F i).order) : Prop :=
  ∀ a∈D.atGuest i,z∈R.roster i .primary [] a → ∀ x,T.entryRead M h P δ e ε a x

variable (p0 : 0≤P) (profile : ∀ u,Box (A.profile h.val.site u) P)
    (e0 : 0≤e) (eps : 0≤ε)

include p0 profile hs ht e0 eps in
theorem mean_correction (a) (x : B.Idx a) (read : T.entryRead M h P δ e ε a x) :
    Box (M.mean h (T.correction a x)) (((B.job a).siteWeight x:Rat)*ε) := by
  unfold correction
  rw [M.mean_scale]
  by_cases zero : T.width a x=0
  · rw [T.zero zero,Rat.zero_mul]
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := (B.job a).siteWeight x)) eps
    exact ⟨by grind,q⟩
  have val := (T.item a x).read_increment B.supply B.bank.probability M h hs ht
    (Rat.le_trans (by decide) B.window.constant) B.rate P δ e ε p0 profile e0 eps
    (B.prior a) (R.ExceptionalPrimary a) (read zero)
  exact ((T.bounded a x).mul val).weaken (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (T.small a x)) eps)

include p0 profile hs ht e0 eps in
theorem mean_post (cost : D.Costed w N limit) (dom : D.Recrop U)
    (z : Fin (F i).order) (read : T.PinRead M h P δ e ε z) :
    Box (M.mean h (T.post z)) ((U.fixedTest i [] z:Rat)*ε) :=
  R.read_sitePost B.label B.slots B.edges M h cost dom i .primary [] T.payload z ε eps
    (fun a m n x => T.mean_correction M h hs ht P δ e ε p0 profile e0 eps a x (read a m n x))

end BHPT.AtomPrep.PinMerge.BulkReport
