module
public import BHPT.PhysicalJoin

@[expose] public section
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
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)

/- Each job contributes to at most one pin site, even when only
some guest fibres are counted. -/
include cost α0 rate in
theorem pinJobs (z y : Fin v) (T : List X.HostHub) (nd : T.Nodup)
    (W : List (Fin g)) (within : ∀ h∈T,h.val.guest∈W) :
    (T.map fun h=>X.plainPinMass J.seat h z y).sum ≤ (W.length:Rat)*(v:Rat)*α := by
  classical
  simp only [X.pin_mass_primary_jobs]
  rw [rat_sum_map_swap]
  apply Rat.le_trans _ (bad_job_mass cost W α α0
    (fun i => Nat.le_trans (J.size i) (by have o := J.order; omega)))
  apply rat_sum_map_le
  intro a _
  by_cases hit : ∃ h∈T,R.Held X a h
  · obtain ⟨h,m,t⟩ := hit
    have old := within h m
    have own : h.val.guest=(D.job a).1 := by
      obtain ⟨j,sg,_⟩ := t
      exact (X.hub_guest h).trans sg
    rw [own] at old
    rw [ite_eq_left old]
    apply Rat.le_trans _ (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      ((J.seat.trials a).transition true z y) Rat.natCast_nonneg) rate)
    apply (show ∀ {x y : Rat},x=y→x≤y by intro x y he;rw [he];exact Rat.le_refl)
    apply Eq.trans _ (Lens.one_site T nd m (fun _ => (v:Rat)*(J.seat.law a).forward z y))
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases p : u=h
    · subst u
      simp [t]
    · have no : ¬R.Held X a u := fun o => p (R.held_unique X o t)
      simp [no,p]
  · have zero := List.map_congr_left (l:=T)
      (f:=fun h => if R.Held X a h then (v:Rat)*(J.seat.law a).forward z y else 0)
      (g:=fun _ => 0) (fun h m => ite_eq_right (fun t => hit ⟨h,m,t⟩))
    rw [zero,rat_sum_const,Rat.mul_zero]
    split
    · exact α0
    exact Rat.le_refl

include cost α0 rate in
theorem pinJobs_all (z y : Fin v) :
    (X.hub.attach.map fun h=>X.plainPinMass J.seat h z y).sum≤(g:Rat)*(v:Rat)*α := by
  have nd : X.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
    (fun _ _ ne eq => ne (congrArg hubKey eq)) X.hub_key_nd
  have an : X.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
    (fun _ _ ne eq => ne (congrArg Subtype.val eq)) (by rwa [List.attach_map_subtype_val])
  simpa only [List.length_finRange] using X.pinJobs J cost α0 rate z y X.hub.attach an
    (List.finRange g) (fun h _=>List.mem_finRange _)

theorem pinJobs_nonneg (z y : Fin v) (h : X.HostHub) :
    0≤X.plainPinMass J.seat h z y := by
  rw [X.pin_mass_primary_jobs]
  apply sum_nonneg
  intro a _
  split
  · exact Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg _ _ _)
  exact Rat.le_refl

include cost α0 rate in
theorem pinJobs_one (z y : Fin v) (h : X.HostHub) :
    Box (X.plainPinMass J.seat h z y) (α*(v:Rat)) := by
  have b := X.pinJobs J cost α0 rate z y [h] (by simp) [h.val.guest]
    (by intro u m;rw [List.mem_singleton.mp m];simp)
  have m := X.pinJobs_nonneg J z y h
  simp at b
  exact ⟨by grind,by grind⟩

/- Quantitative quota bound. Here q is a calibration parameter, not
a permanent factor in the post-merge estimate. -/
include cost α0 rate low in
theorem pinJobs_quota (offer : BulkHubOffer B X.hub) (z y : Fin v) (h : X.HostHub) :
    Box ((v:Rat)⁻¹*(X.plainPinMass J.seat h z y*(h.val.pins:Rat)⁻¹))
      ((v:Rat)⁻¹*(α*(q:Rat))) := by
  classical
  let f (u : HubPlacement v g) : Rat :=
    if m : u∈X.hub then X.plainPinMass J.seat ⟨u,m⟩ z y else 0
  have b : ∀ u∈X.hub,Box (f u) (α*(v:Rat)) := by
    intro u m
    rw [show f u=X.plainPinMass J.seat ⟨u,m⟩ z y by simp [f,m]]
    exact X.pinJobs_one J cost α0 rate z y _
  let W := BulkHubPrice.ofTotal X.hub offer.active q low f α α0 b
  have g := W.fee J.v0 _ h.property
  change Box ((v:Rat)⁻¹*(f h.val*(h.val.pins:Rat)⁻¹)) _ at g
  rwa [show f h.val=X.plainPinMass J.seat h z y by simp [f,h.property]] at g

include supply pos in
theorem pin_live_slot (i : Fin g) (y : Fin v) (m : Q.common i [y]) :
    0<(B.density (guestSlotPort i y,I.ordinarySlot))⁻¹ ∧
    (B.density (guestSlotPort i y,I.ordinarySlot))⁻¹≤ρ⁻¹ := by
  have l := supply.fresh i y (m.1 y (by simp)) _ (.inl rfl)
  have d : 0<B.density (guestSlotPort i y,I.ordinarySlot) := by grind
  refine ⟨Rat.inv_pos.mpr d,?_⟩
  apply Rat.le_of_mul_le_mul_right _ d
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt d)]
  have t := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)] at t

def hubArrivalCap (v q : Nat) (α ρ : Rat) := (v:Rat)⁻¹*(α*(q:Rat))*ρ⁻¹

theorem hub_cap_nonneg (v0 : 0<v) (α0 : 0≤α) (pos : 0<ρ) :
    0≤hubArrivalCap v q α ρ :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    (Rat.mul_nonneg α0 Rat.natCast_nonneg)) (Rat.le_of_lt (Rat.inv_pos.mpr pos))

include supply pos cost α0 rate low in
theorem opposite_bound (offer : BulkHubOffer B X.hub) (y z : Fin v)
    (h : HubPlacement v g) (m : h∈X.hub) :
    Box (X.oppositeCoeff (P:=B) Q I J.seat y z h) (hubArrivalCap v q α ρ) := by
  classical
  rw [oppositeCoeff,dite_eq_left m]
  split
  · rename_i ok
    have d := X.pin_live_slot Q I supply pos h.guest y ok
    exact (X.pinJobs_quota J cost α0 rate q low offer z y ⟨h,m⟩).mul ⟨by grind,d.2⟩
  have t := hub_cap_nonneg q J.v0 α0 pos
  exact ⟨by grind,t⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
