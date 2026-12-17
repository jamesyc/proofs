module
public import BHPT.TerminalIdealSums

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {J : TerminalDensities v g} {leaf : Request v g→Fin v→Rat} {c κ M ε : Rat}

/-- Multiplying a deterministic test coefficient on its common domain
multiplies both observed and ideal weights by that same scalar. -/
theorem request_test_linear (R : Graph v) (allow : Fin g×Fin v→Bool) (q : Request v g)
    (M : Rat) (f : Fin v→Rat) :
    requestTest R allow q (fun z => M*f z)=M*requestTest R allow q f :=
  rat_sum_map_scale _ _ _

theorem ideal_request_test_linear (J : TerminalDensities v g) (q : Request v g)
    (M : Rat) (f : Fin v→Rat) :
    idealRequestTest J q (fun z => M*f z)=M*idealRequestTest J q f := by
  unfold idealRequestTest
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  grind

theorem direction_test_linear (Q : List (Request v g)) (allow : Fin g×Fin v→Bool) (t : EdgeTag v)
    (M : Rat) (f : Request v g→Rat) :
    directionTest Q allow t (fun q => M*f q)=M*directionTest Q allow t f :=
  rat_sum_map_scale _ _ _

theorem ideal_direction_test_linear (Q : List (Request v g)) (J : TerminalDensities v g) (t : EdgeTag v)
    (M : Rat) (f : Request v g→Rat) :
    idealDirectionTest Q J t (fun q => M*f q)=M*idealDirectionTest Q J t f := by
  unfold idealDirectionTest
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  simp only [Rat.div_def]
  grind

theorem slot_test_linear (R : Graph v) (Q : List (Request v g)) (i : Fin g) (z : Fin v)
    (M : Rat) (f : Request v g→Fin v→Rat) :
    slotTest R Q i z (fun q y => M*f q y)=M*slotTest R Q i z f :=
  rat_sum_map_scale _ _ _

theorem ideal_slot_test_linear (Q : List (Request v g)) (J : TerminalDensities v g) (i : Fin g) (z : Fin v)
    (M : Rat) (f : Request v g→Fin v→Rat) :
    idealSlotTest Q J i z (fun q y => M*f q y)=M*idealSlotTest Q J i z f := by
  unfold idealSlotTest
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [Rat.div_def]
  grind

theorem scaled_host_error {v : Nat} {a b M ε : Rat} (v0 : 0<v)
    (H : Box (a-b) (M*(ε*(v:Rat)))) :
    Box (a/(v:Rat)-b/(v:Rat)) (M*ε) := by
  have vp := Rat.natCast_pos.mpr v0
  have e := (Box.abs_self ((v:Rat)⁻¹)).mul H
  rw [Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr vp))] at e
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vp)
  have h : (v:Rat)⁻¹*(M*(ε*(v:Rat)))=M*ε := by grind
  have b : (v:Rat)⁻¹*(a-b)=a/(v:Rat)-b/(v:Rat) := by simp only [Rat.div_def]; grind
  rwa [b,h] at e

theorem unclipped_request_calibration (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (M0 : 0<M)
    (I : TerminalITable R Q allow J M ε) (q : Request v g) (hq : q∈Q) :
    Box (requestMass R (terminalNative Q allow J.unclipped) q.1 q.2-1) (M*ε) := by
  have f := rescale_error (requestTest R allow q) (idealRequestTest J q)
    (fun z => J.coefficient q q.1 z) M (ε*(v:Rat)) M0
    (request_test_linear R allow q) (ideal_request_test_linear J q) (I.tail q hq)
  have h := scaled_host_error (Nat.zero_lt_of_lt q.1.isLt) f
  have eq : (v:Rat)/(v:Rat)=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt q.1.isLt)))
  rw [ideal_request_identity L c0 q,eq] at h
  rw [request_mass_exact R Q allow J q hq]
  exact h

theorem far_direction_calibration (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (M0 : 0<M)
    (I : TerminalITable R Q allow J M ε) (t : EdgeTag v) (he : t.1∈R.edges)
    (far : J.far t.arc=true) :
    Box (directionMass (terminalNative Q allow J) t-idealDirectionMass Q J t) (M*ε) := by
  have f := rescale_error (directionTest Q allow t) (idealDirectionTest Q J t)
    (fun q => J.coefficient q t.arc.1 t.arc.2) M (ε*(v:Rat)) M0
    (direction_test_linear Q allow t) (ideal_direction_test_linear Q J t) (I.direction t he far)
  have h := scaled_host_error (Nat.zero_lt_of_lt t.arc.1.isLt) f
  rwa [←direction_mass_test_exact Q allow J t far,ideal_direction_identity L c0] at h

theorem slot_mass_unclipped_exact (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (i : Fin g) (z : Fin v) (ok : allow (i,z)=true) :
    slotMass R (terminalNative Q allow J.unclipped) z i=
      slotTest R Q i z (fun q y => J.coefficient q y z)/(v:Rat) := by
  unfold slotMass slotTest
  rw [sum_filter_as_ite,Rat.div_def,Rat.mul_comm _ (v:Rat)⁻¹,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [scaled_native_identity]
  have hz := incident_tag_tail ht
  have flip : t.flip.arc=(t.arc.2,z) := by
    rw [EdgeTag.arc_flip]
    exact Prod.ext rfl hz
  unfold eligible
  rw [flip]
  simp only [ok,Bool.and_true,decide_eq_true_eq]
  by_cases h : (t.arc.2,i)∈Q <;> simp [h,Rat.div_def,Rat.mul_comm]

theorem unclipped_slot_calibration (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (M0 : 0<M)
    (I : TerminalITable R Q allow J M ε) (i : Fin g) (z : Fin v) (ok : allow (i,z)=true) :
    Box (slotMass R (terminalNative Q allow J.unclipped) z i-
      slotTarget Q leaf i z/J.mask i z) (M*ε) := by
  let f q y := J.coefficient q y z
  let f' q y := M⁻¹*f q y
  let obs := slotTest R Q i z
  let ideal := idealSlotTest Q J i z
  have e := (Box.abs_self M).mul (I.slot i z ok)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt M0)] at e
  have eq : (fun q y => M*f' q y)=f := by
    funext q y
    have h := Rat.mul_inv_cancel M (Rat.ne_of_gt M0)
    dsimp [f']
    grind
  change Box (M*(obs f'-ideal f')) _ at e
  have mul_sub : M*(obs f'-ideal f')=M*obs f'-M*ideal f' := by grind
  rw [mul_sub,←slot_test_linear,←ideal_slot_test_linear,eq] at e
  have h := scaled_host_error (Nat.zero_lt_of_lt z.isLt) e
  change Box (slotTest R Q i z (fun q y => J.coefficient q y z)/(v:Rat)-
    idealSlotTest Q J i z (fun q y => J.coefficient q y z)/(v:Rat)) _ at h
  rwa [←slot_mass_unclipped_exact R Q allow J i z ok,ideal_slot_identity L c0] at h

end BHPT.TerminalMoments
