module
public import BHPT.PathCaseAPairFullMenu
public import BHPT.PathCaseAPairInteriorCap

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r w t : Nat} {F : Family g} {U : AtomDecomposition F K} (D₁ : U.Trim)
    {R : D₁.body.Expansion} (X : U.Scaffold v) (S : SeatPlan R v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D₁.body.Costed w v L) (base : U.Costed t v L')
    (dom : D₁.body.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (A : BulkHubOffer B X.hub) (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (v0 : 0<v) (within : ∀ i,(F i).order≤v)
    {K₁ : Rat} (K0 : 0≤K₁) (cap : ∀ a y z,(S.law a).joint (y,z)≤K₁)

variable (hcap : a≤1) (mark : Fin D₁.body.jobs.length→Nat→Bool) {κ Hlaw : Rat}
    (κ0 : 0≤κ) (p0 : 0≤S.p) (limits : ∀ a,(S.law a).Envelope κ Hlaw)

local notation "Pairs" => X.pathPhysicalColumns S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap hcap
local notation "Cint" => (2*α^2+4)
local notation "Interior" => PathInteriorProbe.menu Q B I S mark supply pos
  (Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg α0)) (by decide) : 0≤Cint) v0
  (S.path_predraw_interior_cap D₁ mark within κ0 α0 p0 rate limits)

/-- Concrete pre-draw P portfolio. Both physical signs and interior
normalization are read on the original paint, before selecting old pins. -/
noncomputable def pathObservedPairColumns : List (BulkColumn v g c) := Pairs ++ Interior

local notation "Portfolio" => X.pathObservedPairColumns D₁ S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap hcap mark κ0 p0 limits

theorem path_observed_pair_count :
    (Portfolio).length ≤ Edge.capacity v*8+v*X.hub.length+v^2 := by
  unfold pathObservedPairColumns
  rw [List.length_append,PathInteriorProbe.menu_count]
  exact Nat.add_le_add_right (X.path_physical_column_count S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap hcap) _

theorem path_observed_pair_eligible (d N W : Nat) (rad : d≤r) (sk : d≤X.bound.radius)
    (guest : g≤2*v)
    (slot : ∀ i z,P.staticSlot i z=true →
      ¬Within (hubIncidence (rosterHome X.hub)) (d+d) (.inr i) (.inl z))
    (bc : (2*v:Nat)*pathPrimaryCap v K₁ C ρ≤(N:Rat))
    (bo : ((2*(D₀+1):Nat):Rat)*(α*(q:Rat)*ρ⁻¹) ≤(N:Rat))
    (bg : ((2*X.gateWidth:Nat):Rat)*(24*gateCost C α ρ)≤(N:Rat))
    (bl : (q:Rat)*a⁻¹≤(N:Rat))
    (bi : 2*Cint*(ρ⁻¹*ρ⁻¹)≤(N:Rat))
    (wo : D₀+3≤W) (wg : X.gateWidth+1≤W) (wi : 3≤W) :
    ∀ L∈Portfolio,X.admissibleTest d N W L := by
  have equal : ((2*v:Nat):Rat)*PathInteriorProbe.amplitude v Cint ρ=2*Cint*(ρ⁻¹*ρ⁻¹) := by
    rw [Rat.natCast_mul,PathInteriorProbe.amplitude,Rat.div_def]
    have vne := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
    rw [Rat.mul_assoc,←Rat.mul_assoc (v:Rat),←Rat.mul_assoc (v:Rat),
      Rat.mul_comm (v:Rat) Cint,Rat.mul_assoc Cint,Rat.mul_inv_cancel _ vne,Rat.mul_one,←Rat.mul_assoc]
    rfl
  intro L mem
  rcases List.mem_append.mp mem with m|m
  · exact X.path_physical_columns_eligible S Q I P H supply pos cost base dom α0 rate A q low
      D₀ degree modest v0 within K0 cap hcap d N W rad sk guest slot bc bo bg bl wo wg L m
  have payment : ((2*v:Nat):Rat)*PathInteriorProbe.amplitude v Cint ρ≤(N:Rat) := equal.symm ▸ bi
  exact PathInteriorProbe.path_interior_menu_eligible Q B I S mark supply pos _ v0
    (S.path_predraw_interior_cap D₁ mark within κ0 α0 p0 rate limits) d N W rad guest payment wi L m

end BHPT.AtomPrep.AtomDecomposition.Scaffold
