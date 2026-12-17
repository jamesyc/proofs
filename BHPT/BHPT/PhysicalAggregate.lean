module
public import BHPT.PhysicalColumns

@[expose] public section
/-! One deterministic error account for both orientations. Its inputs
are the registered paint reads and the injection inequality output
by Stage.take_all_with_gate. No edge-dependent slack is assumed. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r n w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (J : TipBook R X n)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    (A : BulkHubOffer B X.hub) (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (modest : U.Modest (U.tariff [.direct]) (24*v))

    (hcap : a≤1)
    (owner : A.profile=J.book.pin.O) (ζ0 : 0≤M.ζ)
    (old : ∀ i,(D i).old=(U i).old) (shape : P.base=(J.law none).first)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {d₀ : Nat} (hostdegree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤d₀)
    {δ e : Rat} (e0 : 0≤e) (δ0 : 0≤δ)
    (read : ∀ l : BulkColumn v g c,l∈(X.physicalColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest hcap) → l.Read B M.d M.k M.ω M.σ δ e)
    (g₀ b₀ : Nat)
    (guard : ∀ h∈X.hub,(guardTargets X.hub M.old M.sk M.Z M.radius h).length≤g₀)
    (ban : ∀ z,(directBan P z).length≤b₀)

def linkBill (v q g₀ b₀ : Nat) (rate M ζ t a δ e : Rat) : Rat :=
  3*δ+a⁻¹*2*rate*e + (q:Rat)*(a⁻¹*t) + ζ*(a⁻¹*M) +
    (g₀:Rat)*(a⁻¹*(v:Rat)⁻¹*M) + (b₀:Rat)*((v:Rat)⁻¹*M)

def edgeLink : Rat :=
  linkBill v q g₀ b₀ (B.bank.scale*A.upper) J.M M.ζ (1/((2^B.rounds:Nat):Rat)) a δ e

include H e0 δ0 ζ0 in
theorem edge_link_nonneg : 0≤X.edgeLink J A M q (a:=a) (δ:=δ) (e:=e) g₀ b₀ := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr H.rate.positive)
  have vp := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have rt := Rat.mul_nonneg B.bank.scale_nonneg A.upper0
  have dt := ratio_nonneg (show (0:Rat)≤1 by decide) (Nat.pow_pos (n:=B.rounds) (by decide : 0<2))
  have m0 : 0≤J.M := by have m := J.m1;grind
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
    (Rat.mul_nonneg (by decide) δ0) (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg inv (by decide)) rt) e0))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg inv dt)))
      (Rat.mul_nonneg ζ0 (Rat.mul_nonneg inv m0)))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (Rat.mul_nonneg inv vp) m0)))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg vp m0))

include H low guard ban in
theorem direct_link_fee (z : Fin v) (h : X.HostHub) :
    H.fee hcap z M h J.M δ e≤X.edgeLink J A M q (a:=a) (δ:=δ) (e:=e) g₀ b₀ := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr H.rate.positive)
  have vp := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have hp := Rat.natCast_pos.mpr (A.active _ h.property)
  have room := Rat.natCast_le_natCast.mpr (low h.val h.property)
  rw [Rat.natCast_mul] at room
  have q₁ := Rat.mul_le_mul_of_nonneg_right room (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hp),Rat.mul_one] at q₁
  have dt := ratio_nonneg (show (0:Rat)≤1 by decide) (Nat.pow_pos (n:=B.rounds) (by decide : 0<2))
  have toll := Rat.mul_le_mul_of_nonneg_right q₁ (Rat.mul_nonneg inv dt)
  have m0 : 0≤J.M := by have m := J.m1;grind
  have left := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (guard _ h.property))
    (Rat.mul_nonneg (Rat.mul_nonneg inv vp) m0)
  have right := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (ban z))
    (Rat.mul_nonneg vp m0)
  simp only [fee,BulkSelection.loss,BulkLink.toll,gateLink,Rat.one_mul,Rat.mul_one,
    edgeLink,linkBill]
  exact rat_add_le (rat_add_le (rat_add_le (rat_add_le Rat.le_refl (by
    rw [←Rat.mul_assoc,←Rat.mul_assoc]
    rw [←Rat.mul_assoc] at toll
    exact toll)) Rat.le_refl) left) right

noncomputable def physicalDebit (C α ρ a δ e : Rat) (d₀ : Nat) : Rat :=
  M.ζ*((g:Rat)*(v:Rat)*(4*J.M)) +
    (1+M.ζ)*(2*((J.a*d₀:Nat):Rat)*(v:Rat)*(J.M*α)) +
    (v:Rat)^2*(2*X.hubToll B A q ρ α δ e +
      2*(3*δ+(g:Rat)*(2*X.primaryCost J C ρ)*e) +
      oldToll C α ρ δ e (X.edgeLink J A M q (a:=a) (δ:=δ) (e:=e) g₀ b₀))

include read guard ban price old shape owner ζ0 e0 δ0 hostdegree in
theorem old_estimate_uniform (f : Edge v) (clear : f.low∉Q.banned (.inl f.high)) :
    let st := BulkGauge.state B M.d M.k M.ω
    J.seat.oldEstimate Q B I st M.σ ((aux P).tags st M.σ) X (M.namedStock same) f -
      J.seat.pairTarget f ≤ X.physicalDebit J A M q g₀ b₀ C α ρ a δ e d₀ := by
  intro st
  have link := X.link_receipts J Q I P H supply pos cost base dom α0 rate A M q low D₀ degree
    modest hcap read
  have turns := X.edge_receipts J Q I P H supply pos cost base dom α0 rate A M q low D₀ degree
    modest hcap read f clear
  have v₀ := X.edge_link_nonneg J P H A M q ζ0 e0 δ0 g₀ b₀
  have t := X.old_estimate_paid J Q I P H supply pos cost base dom α0 rate M same D₀ degree _ _ _
    modest price old shape owner ζ0 hostdegree e0 hcap v₀
    (fun z h m=>⟨link z h m,X.direct_link_fee J P H A M q low hcap g₀ b₀ guard ban z h⟩)
    f turns
  have toll (y z : Fin v) := X.pin_paint_toll J Q I supply pos cost α0 rate (A:=A) q low
    D₀ degree _ (hub_cap_nonneg q J.v0 α0 pos) (X.opposite_bound J Q I supply pos cost α0 rate q low A)
    y z (δ:=δ) e0
  have k := rat_add_le (toll f.low f.high) (toll f.high f.low)
  apply Rat.le_trans t
  unfold edgePaintToll physicalDebit
  apply rat_add_le Rat.le_refl
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg Rat.natCast_nonneg)
  apply rat_add_le _ Rat.le_refl
  apply rat_add_le _ Rat.le_refl
  exact Rat.le_trans k (by grind)

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (init : NativeAnchorState D v O E) {τ₀ τ₁ : Rat}
    (bank : let st := BulkGauge.state B M.d M.k M.ω
      ∀ f : Edge v,J.seat.pairBank Q B I st M.σ init ((aux P).tags st M.σ) f ≤
        J.seat.oldEstimate Q B I st M.σ ((aux P).tags st M.σ) X (M.namedStock same) f +
          (v:Rat)^2*(Decomp.Stage.skeletonFee v w (ρ⁻¹*α)+τ₀+τ₁))

include bank read guard ban price old shape owner ζ0 e0 δ0 hostdegree in
theorem bank_uniform (f : Edge v) (clear : f.low∉Q.banned (.inl f.high)) :
    let st := BulkGauge.state B M.d M.k M.ω
    J.seat.pairBank Q B I st M.σ init ((aux P).tags st M.σ) f -
      J.seat.pairTarget f ≤ X.physicalDebit J A M q g₀ b₀ C α ρ a δ e d₀ +
        (v:Rat)^2*(Decomp.Stage.skeletonFee v w (ρ⁻¹*α)+τ₀+τ₁) := by
  intro st
  have bound := X.old_estimate_uniform J Q I P H supply pos cost base dom α0 rate A M same
    q low D₀ degree modest hcap owner ζ0 old shape price hostdegree e0 δ0 read g₀ b₀ guard ban f clear
  have pred := bank f
  dsimp only at bound pred
  exact (show ∀ u x y a b : Rat,u≤x+b→x-y≤a→u-y≤a+b by
    intro u x y a b hb ha;grind) _ _ _ _ _ pred bound

end BHPT.AtomPrep.AtomDecomposition.Scaffold
