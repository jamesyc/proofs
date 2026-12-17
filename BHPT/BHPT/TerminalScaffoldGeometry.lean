module
public import BHPT.TerminalScaffoldDemand
public import BHPT.AtomSkeletonBudget
public import BHPT.AtomHubAdmissions

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

/-- Both sides of the actual incidence graph stay within the same
lower-pile multiplier. No charge to a synthetic hub bound is needed. -/
theorem roster_degree_from_scaled_piles {v g : Nat} (H : List (HubPlacement v g))
    (v0 : 0 < v) (P : Nat) (low : ∀ h∈H,v≤P*h.pins)
    (host : ∀ x,hostPinLoad H x≤v) (guest : ∀ i,guestPinLoad H i≤v) :
    ∀ x,(rosterIncidence H x).length≤P := by
  intro x
  have mass : pinMassOn H x≤v := by
    cases x with
    | inl j => rw [actual_host_pin_mass]; exact host j
    | inr j => rw [actual_guest_pin_mass]; exact guest j
  have sum (L : List (HubPlacement v g)) (sub : L⊆H) :
      L.length*v≤P*(L.map HubPlacement.pins).sum := by
    induction L with
    | nil => simp
    | cons h L ih =>
      have lo := low h (sub (by simp))
      have tail := ih (fun x m => sub (List.mem_cons_of_mem _ m))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
  have a : (rosterIncidence H x).length*v≤P*pinMassOn H x := by
    cases x <;> simp only [rosterIncidence,pinMassOn,List.length_map]
    all_goals apply sum; exact fun _ m => (List.mem_filter.mp m).1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans a (Nat.mul_le_mul_left P mass)) v0

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge TerminalMoments
variable {v g K w l n E : Nat} {F : Family g}

/-- Manufacture the actual old-skeleton plan, rather than taking a
pre-certified plan. A fixed per-host cap pays all real scheduled
marks. The tiny exceptional pocket and the actual exceptional guests
are charged separately from saturation. The normal marginal here is
exactly the previously constructed continuous joint-book row. -/
theorem terminal_skeleton_plan (S : Stage F K w l v) (A : S.Crops)
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (v8 : 8≤v) (hosts : g≤2*v)
    (D r C j : Nat) (deg : ∀ x,(rosterIncidence H x).length≤D)
    (cut : skeletonMassCutoff C j 2≤v)
    (geom : let z := C*(v.log2.log2+1)^j
      D≤2^z ∧ (32*skeletonPerGuest v w K)≤2^z ∧ r≤z ∧
        E*D*skeletonPerGuest v w K≤2^z ∧ E≤2^z) :
    ∃ P : SkeletonPlan H (((S.result A).nonhubSites).map Sigma.fst),
      P.radius=r ∧ P.cap=32*skeletonPerGuest v w K ∧ P.fixedDegree=D ∧
      P.perGuest=skeletonPerGuest v w K ∧ P.pocket=J.pin.exceptional ∧
      P.weight=(fun _ => (J.law none).first) := by
  let Q := skeletonPerGuest v w K
  let B := v/8
  have q0 : 0<Q := by unfold Q skeletonPerGuest; omega
  have sat : v≤16*B := by
    have b0 : 0<B := Nat.div_pos v8 (by decide)
    have e := Nat.mod_add_div v 8
    have m := Nat.mod_lt v (show 0<8 by decide)
    change v%8+8*B=v at e
    omega
  have use : (((S.result A).nonhubSites).map Sigma.fst).length≤B*(32*Q) := by
    have u := Nat.le_trans (S.nonhub_schedule_total A) (Nat.mul_le_mul_right Q hosts)
    have t := Nat.mul_le_mul_right (2*Q) sat
    have u' : 2*v*Q=v*(2*Q) := by ac_rfl
    have t' : (16*B)*(2*Q)=B*(32*Q) := by
      change (16*B)*(2*Q)=B*((16*2)*Q)
      ac_rfl
    rw [u'] at u
    rw [t'] at t
    exact Nat.le_trans u t
  have satR : (B:Rat)*(2:Rat)≤(v:Rat)/4 := by
    have b := Nat.div_mul_le_self v 8
    change B*8≤v at b
    have c := Rat.natCast_le_natCast.mpr b
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def] at c ⊢
    have d := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
    have e : (8:Rat)*(4:Rat)⁻¹=2 := by decide +kernel
    rwa [Rat.mul_assoc,e] at d
  obtain ⟨d,cap,rb,e,p⟩ := geom
  have per : Q≤2^(C*(v.log2.log2+1)^j) := by change 32*Q≤_ at cap; omega
  have mass := skeleton_mass_room_from_cutoff C j 2 (by decide) v cut D Q (32*Q) r (E*D*Q)
    J.pin.exceptional.length B ⟨d,per,cap,rb,e,Nat.le_trans J.pin.exceptional_bound p⟩ satR
  refine ⟨⟨r,32*Q,Nat.mul_pos (by decide) q0,D,Q,B,E*D*Q,
    exceptionalRosterGuest H J.pin.exceptional,J.pin.exceptional,2,by decide,fun _ => (J.law none).first,
    ?_,fun _ => (J.law none).first_sum,deg,S.nonhub_schedule_each A,
    S.nonhub_schedule_exception A J D (fun x => deg (.inl x)),use,mass⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i y
  have p := J.marginals none y (J.normal_all y)
  exact ⟨Rat.le_trans a0 p.1,Rat.le_trans p.2.1 (by grind)⟩

end BHPT.AtomPrep.Decomp.Stage
