module
public import BHPT.PathCaseAPairPrimaryMenu

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (S : SeatPlan R v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) {B : BulkPaint v g c}
    {ρ : Rat} (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L : Fin g→Nat} (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v)
    (v0 : 0<v) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (A : BulkHubOffer B X.hub)
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)

include cost within α0 rate in
theorem path_pin_mass_one (z y : Fin v) (h : X.HostHub) :
    Box (X.plainPinMass S h z y) (α*(v:Rat)) := by
  classical
  rw [X.pin_mass_primary_jobs]
  have nonneg : 0≤((List.finRange D.jobs.length).map fun a=>
    if R.Held X a h then (v:Rat)*(S.law a).forward z y else 0).sum := by
    apply sum_nonneg
    intro a _
    split
    · exact Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg _ _ _)
    · exact Rat.le_refl
  refine ⟨by have h := Rat.mul_nonneg α0 (Rat.natCast_nonneg (a:=v)); grind,?_⟩
  have m := rat_sum_map_le (List.finRange D.jobs.length)
    (fun a=>if R.Held X a h then (v:Rat)*(S.law a).forward z y else 0)
    (fun a=>if (D.job a).1∈[h.val.guest] then α else 0) (fun a _=>by
      by_cases on : R.Held X a h
      · have own : (D.job a).1=h.val.guest := by
          obtain ⟨j,guest,_⟩ := on
          exact (X.hub_guest h).symm ▸ guest.symm
        rw [ite_eq_left on,ite_eq_left (List.mem_singleton.mpr own)]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ((S.trials a).transition true z y)
          Rat.natCast_nonneg) rate
      · rw [ite_eq_right on]
        split
        · exact α0
        · exact Rat.le_refl)
  have b := bad_job_mass cost [h.val.guest] α α0 within
  simp only [List.length_singleton,Rat.natCast_ofNat,Rat.one_mul,Rat.mul_comm (v:Rat)] at b
  exact Rat.le_trans m b

include cost within α0 rate A low v0 in
theorem path_pin_jobs_quota (z y : Fin v) (h : X.HostHub) :
    Box ((v:Rat)⁻¹*(X.plainPinMass S h z y*(h.val.pins:Rat)⁻¹)) ((v:Rat)⁻¹*(α*(q:Rat))) := by
  classical
  let f (u : HubPlacement v g) := if m : u∈X.hub then X.plainPinMass S ⟨u,m⟩ z y else 0
  have b : ∀ u∈X.hub,Box (f u) (α*(v:Rat)) := by
    intro u m
    rw [show f u=X.plainPinMass S ⟨u,m⟩ z y by simp [f,m]]
    exact X.path_pin_mass_one S cost within α0 rate z y _
  let W := BulkHubPrice.ofTotal X.hub A.active q low f α α0 b
  have g := W.fee v0 _ h.property
  change Box ((v:Rat)⁻¹*(f h.val*(h.val.pins:Rat)⁻¹)) _ at g
  rwa [show f h.val=X.plainPinMass S h z y by simp [f,h.property]] at g

include cost within v0 α0 rate A low supply pos in
theorem path_opposite_bound (y z : Fin v) (h : HubPlacement v g) (m : h∈X.hub) :
    Box (X.oppositeCoeff (P:=B) Q I S y z h) (hubArrivalCap v q α ρ) := by
  classical
  rw [oppositeCoeff,dite_eq_left m]
  split
  · rename_i ok
    have d := X.pin_live_slot Q I supply pos h.guest y ok
    exact (X.path_pin_jobs_quota S cost within v0 α0 rate A q low z y ⟨h,m⟩).mul ⟨by grind,d.2⟩
  have t := hub_cap_nonneg q v0 α0 pos
  exact ⟨by grind,t⟩

noncomputable def pathPinColumn (y z : Fin v) :=
  X.physicalPinColumn (A:=A) Q I S D₀ degree (hubArrivalCap v q α ρ)
    (hub_cap_nonneg q v0 α0 pos) (X.path_opposite_bound S Q I supply pos cost within v0 α0 rate A q low) y z

end BHPT.AtomPrep.AtomDecomposition.Scaffold
