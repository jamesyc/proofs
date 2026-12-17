module
public import BHPT.PathCaseAPairPinReceipts
public import BHPT.GateReceipt

@[expose] public section

/-! Native P deterministic old forecast, priced against its uncensored
pre-draw two-shore target. The held pins, new primaries, and signed old
direct tags are matched to disjoint parts of this same comparison. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor PathCase.PTilt
variable {v g K c r n w t E : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (S : SeatPlan R v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c} (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L') (dom : D.Recrop U)
    {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    {A : BulkHubOffer B X.hub} (M₀ : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap)
    (small : ∀ y z,∀ h∈X.hub,Box (X.oppositeCoeff (P:=B) Q I S y z h) cap)
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (within : ∀ i,(F i).order≤v)
    (old : ∀ i,(D i).old=(U i).old) (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)

variable {β M : Rat} {V : LoadProfile v} (J : RosterJointBook X.hub n E β M V)
    {I₀ : Input v} (CJ : PathJointBook J I₀)
    (β0 : 0<β/2) (β1 : β/2≤1) (M1 : 1≤M+β/2)
    (regular : J.RegularSources)
    (law : ∀ a,S.law a=CJ.cutLaw I₀.positive β0 β1 M1 (R.pinType X a))
    (origin : P.base=(J.law none).first) (owner : A.profile=J.pin.O)
    (M0 : 0≤M) (ζ0 : 0≤M₀.ζ)
    {δ e : Rat} (e0 : 0≤e) (hcap : a≤1)
    {ε : Rat} (ε0 : 0≤ε)
    (link : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true→
      H.tested hcap z M₀ h δ e ∧ H.fee hcap z M₀ h M δ e≤ε)
    (K₀ : Rat) (K0 : 0≤K₀)
    (coeff : ∀ y z i,Box (NewPrimaryProbe.weight Q (aux P) S y z i*
      BulkGauge.gain B (NewPrimaryProbe.ports Q I (aux P) y z i)) K₀)

include within old disj law regular origin owner M0 ζ0 price e0 hcap ε0 link in
theorem path_paid_projection_to_target (f : Edge v)
    (reads : ∀ y z,(y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low)→
      (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small y z).Read B M₀.d M₀.k M₀.ω M₀.σ δ e ∧
      (NewPrimaryProbe.column Q B I (aux P) S y z K₀ K0 (coeff y z)).Read B M₀.d M₀.k M₀.ω M₀.σ δ e)
    (gate : X.gateTests Q I P H supply pos S cost base dom α0 rate modest
      M₀.d M₀.k M₀.ω M₀.σ (δ:=δ) (e:=e) f) :
    let st := BulkGauge.state B M₀.d M₀.k M₀.ω
    S.oldEstimate Q B I st M₀.σ ((aux P).tags st M₀.σ) X (M₀.namedStock same) f-S.pairTarget f≤
      M₀.ζ*S.pairTarget f+(1+M₀.ζ)*(2*(J.badGuests.length:Rat)*(v:Rat)*(M*α))+
      (v:Rat)^2*(X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small δ e f.low f.high+
        X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small δ e f.high f.low+
        2*(3*δ+(g:Rat)*(2*K₀)*e)+oldToll C α ρ δ e ε) := by
  intro st
  have src (a : Fin D.jobs.length) (live : R.NewPrimary a) : (S.law a).first=(aux P).base := by
    change (S.law a).first=P.base
    rw [origin]
    exact X.path_new_working_base S J CJ β0 β1 M1 law old disj a live
  have pin := X.path_native_pin_projection cost within S dom J CJ β0 β1 M1 regular law
    M₀ Q I same D₀ degree cap cap0 small supply pos α0 rate owner f δ e M0 ζ0
    (fun y z h=>(reads y z h).1)
  have debt := X.old_upper Q I P H supply pos S cost base dom α0 rate modest price e0
    hcap M₀ same M0 (fun h y=>by rw [owner]; exact J.pin.absolute _ y)
    (fun h=>by rw [owner]; exact J.pin.normalized _) ε0 link f gate
  have new (y z : Fin v) (q : y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low) :=
    NewPrimaryProbe.path_native_new_contact_paint X S Q B I (aux P) y z K₀ K0 (coeff y z)
      M₀.d M₀.k M₀.ω M₀.σ cost disj old I₀.positive src H.stocks.symm
      (by intro i m; rw [H.density]; rfl)
      (fun i u m=>(X.primary_density Q I P H supply pos y z i u m).1) δ e e0 (reads y z q).2
  have l := new f.low f.high (.inl ⟨rfl,rfl⟩)
  have h := new f.high f.low (.inr ⟨rfl,rfl⟩)
  dsimp only at l h debt ⊢
  rw [R.exact_pair_target_rejoin X S]
  unfold SeatPlan.oldEstimate
  dsimp only
  have d := Rat.mul_le_mul_of_nonneg_left debt (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  rw [R.exact_pair_target_rejoin X S] at pin
  grind

end BHPT.AtomPrep.AtomDecomposition.Scaffold
