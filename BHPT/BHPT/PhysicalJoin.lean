module
public import BHPT.PhysicalNewFee

@[expose] public section
/-! Both ordered arrivals and both signed predecessor responses are
charged once to the one undirected target. No label or injection
survives on the right, and no read uses a second paint experiment. -/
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
    {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ y z,∀ h∈X.hub,
      Box (X.oppositeCoeff (P:=B) Q I J.seat y z h) cap)
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (old : ∀ i,(D i).old=(U i).old) (shape : P.base=(J.law none).first)
    (owner : A.profile=J.book.pin.O) (ζ0 : 0≤M.ζ)
    {d₀ : Nat} (hostdegree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤d₀)
    {δ e : Rat} (e0 : 0≤e) (hcap : a≤1)
    {ε : Rat} (ε0 : 0≤ε)
    (link : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true →
      H.tested hcap z M h δ e ∧ H.fee hcap z M h J.M δ e≤ε)

def edgePaintRead (δ e : Rat) (f : Edge v) : Prop :=
  (∀ y z,(y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low) →
    (X.primaryColumn J Q I P H supply pos cost y z).Read B M.d M.k M.ω M.σ δ e ∧
    (X.physicalPinColumn (A:=A) Q I J.seat D₀ degree cap cap0 small y z).Read
      B M.d M.k M.ω M.σ δ e) ∧
  X.gateTests Q I P H supply pos J.seat cost base dom α0 rate modest M.d M.k M.ω M.σ
    (δ:=δ) (e:=e) f

noncomputable def edgePaintToll (δ e ε : Rat) (d₀ : Nat) (f : Edge v) : Rat :=
  M.ζ*((g:Rat)*(v:Rat)*(4*J.M)) +
    (1+M.ζ)*(2*((J.a*d₀:Nat):Rat)*(v:Rat)*(J.M*α)) +
    (v:Rat)^2*(X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e f.low f.high +
      X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e f.high f.low +
      2*(3*δ+(g:Rat)*(2*X.primaryCost J C ρ)*e)+oldToll C α ρ δ e ε)

private theorem edge_scalar {p p₁ p₂ u u₁ w w₁ d r r' b b' q l x : Rat}
    (q0 : 0≤q) (pin : q*p-(p₁+p₂)≤r+r'+q*(b+b'))
    (a : u≤u₁+q*l) (c : w≤w₁+q*l) (t : d≤x) :
    q*p+(u+w)+q*d-((p₁+p₂)+(w₁+u₁))≤r+r'+q*(b+b'+2*l+x) := by
  have h := Rat.mul_le_mul_of_nonneg_left t q0
  grind

include owner ζ0 hostdegree link price hcap ε0 old shape e0 in
theorem old_estimate_paid (f : Edge v)
    (reads : X.edgePaintRead J Q I P H supply pos cost base dom α0 rate M D₀ degree
      cap cap0 small modest δ e f) :
    let st := BulkGauge.state B M.d M.k M.ω
    J.seat.oldEstimate Q B I st M.σ ((aux P).tags st M.σ) X (M.namedStock same) f -
      J.seat.pairTarget f ≤ X.edgePaintToll (C:=C) (α:=α) (ρ:=ρ)
        J Q I M D₀ degree cap cap0 small δ e ε d₀ f := by
  intro st
  have r₁ := reads.1 _ _ (.inl ⟨rfl,rfl⟩)
  have r₂ := reads.1 _ _ (.inr ⟨rfl,rfl⟩)
  have p := X.native_physical_pin_paid J cost M Q I same D₀ degree cap cap0 small supply pos
    α0 rate owner ζ0 f δ e hostdegree r₁.2 r₂.2
  have d := X.old_upper Q I P H supply pos J.seat cost base dom α0 rate modest price e0
    hcap M same (by have m := J.m1;grind : 0≤J.M)
    (fun h y=>by rw [owner]; exact J.book.pin.absolute _ y)
    (fun h=>by rw [owner];exact J.book.pin.normalized _) ε0 link f reads.2
  have u := X.primary_receipt J Q I P H supply pos cost M old shape e0 f.low f.high r₁.1
  have w := X.primary_receipt J Q I P H supply pos cost M old shape e0 f.high f.low r₂.1
  rw [R.exact_pair_target_rejoin X]
  exact edge_scalar (Rat.pow_nonneg Rat.natCast_nonneg) p u w d

end BHPT.AtomPrep.AtomDecomposition.Scaffold
