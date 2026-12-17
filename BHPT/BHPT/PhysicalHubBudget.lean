module
public import BHPT.PhysicalSourceJoin

@[expose] public section

/-! The pin invoice is uniform in the target host. The same
pre-draw guard cutoff as for the unweighted incoming test suffices.
Choose the final dyadic depth after Q and the degree cap are fixed. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)

local notation "V" => (v:Rat)
local notation "fee" => X.primary_modest R ready.original cost J.same J.v0 ready.fits

def hubBudget (v : Nat) (ζ M Δ δ e : Rat) : Rat :=
  (v:Rat)^2*(7*ζ+3*δ+48*Δ*e+48*ζ*M)

private theorem rounding {v D₀ Q t h : Nat} {ζ : Rat}
    (count : h≤(D₀+1)*(2*v))
    (bits : ((48*(D₀+1)*Q:Nat):Rat)≤ζ*((2^t:Nat):Rat)) :
    (v:Rat)*(h:Rat)*(24*(Q:Rat)/((2^t:Nat):Rat))≤(v:Rat)^2*ζ := by
  have p : 0<((2^t:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have u := Rat.natCast_le_natCast.mpr count
  rw [Rat.natCast_mul,Rat.natCast_mul (a:=2),Rat.natCast_ofNat] at u
  rw [Rat.natCast_mul,Rat.natCast_mul (a:=48),Rat.natCast_ofNat] at bits
  have f := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg
    (Rat.natCast_nonneg (a:=v)) (Rat.mul_nonneg (show (0:Rat)≤24 by decide)
      (Rat.natCast_nonneg (a:=Q))))
  have t' := Rat.mul_le_mul_of_nonneg_left bits (Rat.pow_nonneg (Rat.natCast_nonneg (a:=v)) (n:=2))
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.mul_assoc _ (_/_),Rat.div_mul_cancel (Rat.ne_of_gt p)]
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at *
  grind only

set_option maxHeartbeats 1200000 in
include U I in
theorem hub_budget (bits : ((48*(D₀+1)*Q:Nat):Rat)≤C.ζ*((2^t:Nat):Rat)) (y : Fin v) :
    X.hubFee R fee offer Q low D₀ M J.M δ e y ≤ hubBudget v C.ζ J.M (B.scale*offer.upper) δ e := by
  have guard := I.large.guard
  obtain ⟨_,rows,fd,rad,wid,os⟩ := X.source_calibration_poly J.book I.Ebound H₀ j₁ I.H0 I.poly
  have geo := X.pin_guard_geometry _ _ rows os
  have M0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have inv := guard_fee_at_cutoff (6*H₀) j₁ (Nat.mul_pos (by decide) I.H0)
    J.M C.ζ M0 I.z0 D₀ r X.skeletonEdges X.occupied J.book.pin.exceptional guard
    ⟨I.degree.symm ▸ fd,I.radius.symm ▸ rad,I.degree.symm ▸ wid,geo.1,geo.2⟩ y
  have g := Rat.mul_le_mul_of_nonneg_left inv
    (Rat.mul_nonneg (show (0:Rat)≤24 by decide) (Rat.natCast_nonneg (a:=v)))
  have count := Nat.le_trans (bulk_roster_length X.hub X.hub_key_nd D₀ cap)
    (Nat.mul_le_mul_left _ ready.few)
  have rd : (X.widePrice fee offer Q low).dyadic (T.colors.bulkPaint t scale protect).rounds≤
      V^2*C.ζ := rounding count bits
  rw [Scaffold.hubFee,BulkHubPrice.collateral,U.excess,U.skeleton,U.occupation,U.marked,U.radius,
    I.old,I.occupied,I.depth,hubBudget]
  change (1+C.ζ)*(24*V*BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied
      J.book.pin.exceptional r D₀ J.M y) +
    (V^2*(3*δ+48*(B.scale*offer.upper)*e)+(X.widePrice fee offer Q low).dyadic
      (T.colors.bulkPaint t scale protect).rounds)+C.ζ*(J.M*(48*V*V)) ≤ _
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at rd ⊢
  grind

end BHPT.AtomPrep.Decomp.Stage
