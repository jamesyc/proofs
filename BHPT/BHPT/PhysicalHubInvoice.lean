module
public import BHPT.PhysicalHubLower

@[expose] public section

/-! Instantiate the real pre-draw fee schedule with the original
primary source counts. The cost of the weighted winner column does
not contain a factor K or the reciprocal of the smallest bank size. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun
variable {v g K c w n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion)
    {L L' : Fin g→Nat} (base : U.Costed w v L) (cost : D.Costed w v L')
    (dom : D.Recrop U) (v0 : 0<v) (fit : ∀ i,(F i).order≤v)

include base cost dom v0 fit X in
theorem primary_modest : U.Modest R.primaryWeight (24*v) := by
  have h := modest_short base X.valid.no_hub fit [] (by decide)
  have cmp := primary_priced cost dom R ⟨0,v0⟩
  exact ⟨fun i x m=>Nat.eq_zero_of_le_zero (Nat.le_trans (cmp i x) (Nat.le_of_eq (h.none i x m))),
    fun i=>Nat.le_trans (DegreeLedger.sum_map_le _ _ _ (fun x _=>cmp i x)) (h.row i)⟩

private theorem volume_cap {m s : Rat} (v0 : 0<v)
    (m0 : 0≤m) (price : s≤48*(v:Rat)*(v:Rat)) :
    (v:Rat)⁻¹*(m/(v:Rat)*s)≤48*m := by
  have p := Rat.natCast_pos.mpr v0
  have o := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  have a := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have r := Rat.mul_le_mul_of_nonneg_left price (Rat.mul_nonneg m0 a)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r a)
  rw [show (v:Rat)⁻¹*(m*(v:Rat)⁻¹*(48*(v:Rat)*(v:Rat)))=48*m*
       ((v:Rat)*(v:Rat)⁻¹)*((v:Rat)*(v:Rat)⁻¹) by grind only,o,Rat.mul_one,Rat.mul_one]
  exact Rat.le_refl

variable (fee : U.Modest R.primaryWeight (24*v))
    {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection A)

noncomputable def hubFee (G δ e : Rat) (y : Fin v) :=
  (X.widePrice fee A Q low).collateral A D₀ y M (24*(v:Rat)) G
    (48*(P.bank.scale*A.upper)) (G*(48*(v:Rat)*(v:Rat))) δ e

theorem primary_hub_paid {mask : HubPlacement v g→Fin v→Bool} (same : A.mask=mask)
    (J : TipBook R X n) (guests : g≤2*v) (profile : A.profile=J.book.pin.O)
    (aligned : M.p=M.q) (z0 : 0≤M.ζ) {δ e : Rat} (δ0 : 0≤δ) (e0 : 0≤e)
    (read : ∀ u∈X.wideColumns fee A Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e) (y : Fin v) :
    X.primaryHubGoal R J.book.pin.O y ≤ (v:Rat)*(M.namedStock same).fixedDrift
      (X.pinRow R.primaryWeight) y + X.hubFee R fee A Q low D₀ M J.M δ e y := by
  have col := read _ (List.mem_map_of_mem (a:=y) (List.mem_finRange _))
  have sum := X.wide_mass fee guests
  have L0 : 0≤24*(v:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have G0 : 0≤J.M := by have m:=J.m1;grind
  have scale0 := Rat.mul_nonneg P.bank.scale_nonneg A.upper0
  have e1 := Rat.mul_nonneg (show (0:Rat)≤48 by decide) scale0
  have p : 0≤(v:Rat) := Rat.natCast_nonneg
  have i1 := Rat.mul_nonneg G0
    (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤48 by decide) p) p)
  rw [←profile]
  apply (X.widePrice fee A Q low).weighted_uniform_lower A D₀ degree tag y M
    (X.wideRates R.primaryWeight) rfl same L0 G0 e1 i1 _ (X.wide_box fee)
    (volume_cap A.order scale0 sum) (Rat.mul_le_mul_of_nonneg_left sum G0) aligned z0 δ0 e0 col
  rw [profile]
  exact J.book.pin.absolute

end BHPT.AtomPrep.AtomDecomposition.Scaffold
