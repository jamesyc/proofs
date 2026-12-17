module
public import BHPT.PhysicalDualPlace
public import BHPT.OldGateNative

@[expose] public section

/-! The direct-neighbour exclusion set is not subpolynomial. Its
pin mean requires an actual bulk tape read, not the crude inverse
of the minimum fibre size. One column per host suffices. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble PinSample
variable {v g K c : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v) {a : ChargeRow F} (fee : U.Modest a (24*v))

noncomputable def wideRates (a : ChargeRow F) : FrozenHubCopies.SourceWeights X.hub :=
  X.pinRow a

include fee in
theorem wide_mass (guests : g≤2*v) :
    (X.hub.map (X.wideRates a).rowMass).sum≤48*(v:Rat)*(v:Rat) := by
  have h : X.hubSum a≤48*v*v := by
    apply Nat.le_trans (X.pin_total fee)
    apply Nat.le_trans (Nat.mul_le_mul_right _ guests)
    rw [show 48=2*24 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have a0 := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat,Scaffold.hubSum,cast_sum_nat,List.map_map] at a0
  rw [←List.attach_map_val]
  apply Rat.le_trans _ a0
  apply rat_sum_map_le
  intro h _
  rw [(X.wideRates a).row_mass h]
  exact Rat.le_refl

include fee in
theorem wide_box :
    ∀ h∈X.hub,Box ((X.wideRates a).rowMass h) (24*(v:Rat)) := by
  intro h m
  have b := Rat.natCast_le_natCast.mpr (X.pin_width fee ⟨h,m⟩)
  rw [(X.wideRates a).row_mass ⟨h,m⟩]
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at b
  refine ⟨Rat.le_trans (by have x : 0≤(v:Rat) := Rat.natCast_nonneg;grind)
    Rat.natCast_nonneg,b⟩
variable {P : BulkPaint v g c} (offer : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)

noncomputable def widePrice := offer.weightColumn (X.wideRates a) Q low 24 (by decide)
  (X.wide_box fee)

noncomputable def wideColumns : List (BulkColumn v g c) :=
  (List.finRange v).map fun y =>
    (X.widePrice fee offer Q low).column offer.order offer.unique D₀ degree tag y

theorem wide_columns_eligible (g₀ h r : Nat) (guests : g≤2*v)
    (size : 2*(D₀+1)*(24*Q)≤g₀) (arity : D₀+2≤h) :
    let Y := X.wideColumns fee offer Q low D₀ degree tag
    Y.length=v ∧ (∀ t∈Y,t.Calibrated g₀) ∧
    (∀ t∈Y,t.Far (rosterHome X.hub) r) ∧ (∀ t∈Y,t.arity+1≤h) := by
  intro Y
  have coeff := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_mul,Rat.natCast_mul (a:=24),Rat.natCast_ofNat] at coeff
  refine ⟨by simp [Y,wideColumns],?_,?_,?_⟩
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    apply BulkHubPrice.calibrated _ _ _ _ _ _ _ _ guests
    change ((2*(D₀+1):Nat):Rat)*(24*(Q:Rat))≤_
    exact coeff
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact (X.widePrice fee offer Q low).far offer.order offer.unique D₀ degree tag y r
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact arity

private theorem drift_scalar {v c₀ : Nat} {e δ m t : Rat}
    (v0 : 0<v) (m0 : 0≤m) (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (tm : t≤48*(v:Rat)*(v:Rat)) (mark : 3+96*m≤(c₀:Rat)) :
    (v:Rat)*(3*δ)+(1+e)*(m/(v:Rat)*t)≤(c₀:Rat)*(v:Rat) := by
  have vp := Rat.natCast_pos.mpr v0
  have vl := Rat.le_of_lt vp
  have price := Rat.mul_nonneg m0 (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  have a := Rat.mul_le_mul_of_nonneg_left tm price
  rw [show 48*(v:Rat)*(v:Rat)=(v:Rat)*(48*(v:Rat)) by grind only] at a
  change m/(v:Rat)*t≤m/(v:Rat)*((v:Rat)*(48*(v:Rat))) at a
  rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt vp)] at a
  have f := Rat.mul_le_mul_of_nonneg_left a (by grind : 0≤1+e)
  have b := Rat.mul_le_mul_of_nonneg_right mark vl
  have d := Rat.mul_le_mul_of_nonneg_left d1 vl
  have y := Rat.mul_le_mul_of_nonneg_right e1 (Rat.mul_nonneg m0 vl)
  grind

theorem wide_drift (M : BulkSelection offer)
    {mask : HubPlacement v g→Fin v→Bool} (same : offer.mask=mask)
    (guests : g≤2*v) {c₀ : Nat} {e δ : Rat} (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mark : 3+96*(P.bank.scale*offer.upper)≤(c₀:Rat))
    (read : ∀ u∈X.wideColumns fee offer Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e) (y : Fin v) :
    (M.namedStock same).fixedDrift (X.wideRates a) y≤(c₀:Rat)*(v:Rat) := by
  let V := X.widePrice fee offer Q low
  have col := read _ (List.mem_map_of_mem (a:=y) (List.mem_finRange _))
  have h := V.pressure_shore offer D₀ degree tag y (X.wideRates a).row_mass_nonneg
    M.p M.q M.keep M.p1 (Rat.le_of_lt M.q0) M.q1 δ e e0 M.d M.k M.ω M.σ M.quota col
  change (offer.frozen M.d M.k M.ω M.quota).fixedDrift (X.wideRates a) y≤_
  rw [offer.drift_is_column]
  exact Rat.le_trans h (drift_scalar offer.order
    (Rat.mul_nonneg P.bank.scale_nonneg offer.upper0) e0 e1 d1 (X.wide_mass fee guests) mark)


end BHPT.AtomPrep.AtomDecomposition.Scaffold
