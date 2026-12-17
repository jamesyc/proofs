module
public import BHPT.TerminalClip

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {J : TerminalDensities v g} {leaf : Request v g→Fin v→Rat} {c κ τ M ε : Rat}

theorem request_clipping (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (c1 : c≤1)
    (T : TerminalFrameCounts R Q allow J c τ) (q : Request v g) :
    Box (requestMass R (terminalNative Q allow J) q.1 q.2-
      requestMass R (terminalNative Q allow J.unclipped) q.1 q.2) (τ/(c^4/4)) :=
  clip_sum_bound L c0 c1 T (incidentTags R q.1) (fun _ h => incident_tag_edge h) q.2
    (Nat.zero_lt_of_lt q.1.isLt) (T.close q.1)

theorem slot_clipping (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (c1 : c≤1)
    (T : TerminalFrameCounts R Q allow J c τ) (i : Fin g) (z : Fin v) :
    Box (slotMass R (terminalNative Q allow J) z i-
      slotMass R (terminalNative Q allow J.unclipped) z i) (τ/(c^4/4)) := by
  let F := (incidentTags R z).map EdgeTag.flip
  have near : (((F.filter (fun t => !(J.far t.arc))).length:Nat):Rat)≤τ*(v:Rat) := by
    unfold F
    rw [List.filter_map,List.length_map]
    have e : (fun t : EdgeTag v => !(J.far t.flip.arc))=fun t => !(J.far t.arc) := by
      funext t
      rw [EdgeTag.arc_flip,←T.far_symm]
    simpa only [Function.comp_def,e,closeStock] using T.close z
  have h := clip_sum_bound L c0 c1 T F (fun t ht => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact incident_tag_edge (t := q) hq) i (Nat.zero_lt_of_lt z.isLt) near
  simpa only [F,List.map_map,Function.comp_def,slotMass] using h

theorem forbidden_slot_is_empty (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (i : Fin g) (z : Fin v) (bad : allow (i,z)=false) :
    slotMass R (terminalNative Q allow J) z i=0 := by
  unfold slotMass
  have E t (ht : t∈incidentTags R z) : terminalNative Q allow J t.flip i=0 := by
    apply terminal_native_zero
    unfold eligible
    rw [EdgeTag.arc_flip]
    change (decide ((t.arc.2,i)∈Q) && allow (i,t.arc.1))=false
    rw [incident_tag_tail ht,bad]
    simp
  rw [List.map_congr_left E,rat_sum_const,Rat.mul_zero]

theorem far_pair_calibration (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (M0 : 0<M)
    (T : TerminalFrameCounts R Q allow J c τ) (I : TerminalITable R Q allow J M ε)
    (e : Edge v) (he : e∈R.edges) (far : J.far (EdgeTag.arc (v := v) (e,true))=true) :
    Box (undirectedMass (terminalNative Q allow J) e-1) (2*M*ε+(v:Rat)⁻¹) := by
  let t : EdgeTag v := (e,true)
  have far' : J.far t.flip.arc=true := by rw [EdgeTag.arc_flip,←T.far_symm]; exact far
  have l := far_direction_calibration L c0 M0 I t he far
  have r := far_direction_calibration L c0 M0 I t.flip he far'
  have E := ideal_direction_conservation L c0 t
  have m := l.add r
  have eq : ((directionMass (terminalNative Q allow J) t-idealDirectionMass Q J t)+
      (directionMass (terminalNative Q allow J) t.flip-idealDirectionMass Q J t.flip)) =
      undirectedMass (terminalNative Q allow J) e-(1-(v:Rat)⁻¹) := by
    have tmp : directionMass (terminalNative Q allow J) t+directionMass (terminalNative Q allow J) t.flip=
        undirectedMass (terminalNative Q allow J) e := rfl
    grind
  rw [eq] at m
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt e.low.isLt)
  have i0 := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  exact ⟨by have l := m.1; grind,by have h := m.2; grind⟩

/-- The deterministic Atoms §8 transfer. All loss from close pairs is
charged once in each affected row or tip column; close physical edge
pairs have exact unit sum. The earlier S bulk must supply the ideal
law, the three actual named coefficient tests and the neighborhood
geometry on a real ledger. -/
theorem native_of_terminal_tables (L : IdealTerminalLaw Q J leaf c κ)
    (c0 : 0<c) (c1 : c≤1) (κ0 : 0<κ) (M0 : 0<M) (_ε0 : 0≤ε)
    (T : TerminalFrameCounts R Q allow J c τ) (I : TerminalITable R Q allow J M ε)
    (d η : Rat) (d0 : 0<d) (dc : d≤c) (d4 : d≤c^4/4) (η0 : 0≤η)
    (req : M*ε+τ/(c^4/4)≤η) (arc : 2*M*ε+(v:Rat)⁻¹≤η)
    (slot : 1/(1+κ)+M*ε+τ/(c^4/4)≤1-d) :
    NativeBinary R Q allow (terminalNative Q allow J) d η := by
  refine ⟨T.nodup,T.guests,T.total,terminal_native_zero Q allow J,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t he i legal
    have p := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt t.arc.1.isLt)
    have inv := Rat.le_of_lt (Rat.inv_pos.mpr p)
    obtain ⟨l,h⟩ := terminal_density_range L c0 c1 T t he i legal
    exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right d4 inv) l,
      Rat.le_trans h (div_le_of_denominator (by decide) (Rat.mul_pos d0 p)
        (Rat.mul_le_mul_of_nonneg_right d4 (Rat.le_of_lt p)))⟩
  · intro q hq
    have h := unclipped_request_calibration L c0 M0 I q hq
    have clip := request_clipping L c0 c1 T q
    have total := (h.add clip).weaken req
    exact ⟨by have e := total.1; grind,by have e := total.2; grind⟩
  · intro e he
    let t : EdgeTag v := (e,true)
    cases far : J.far t.arc
    · have exact' := close_pair_exact Q allow J e T.far_symm far
        (fun b => close_pair_positive T c0 (t := (e,b)) he)
      rw [exact']
      exact ⟨by grind,by grind⟩
    · have h := (far_pair_calibration L c0 M0 T I e he far).weaken arc
      exact ⟨by have e := h.1; grind,by have e := h.2; grind⟩
  · intro i z
    cases m : allow (i,z)
    · rw [forbidden_slot_is_empty R Q allow J i z m]
      grind
    · have h := unclipped_slot_calibration L c0 M0 I i z m
      have a := ideal_slot_gap L κ0 i z
      have clip := slot_clipping L c0 c1 T i z
      have b := h.2
      have d := clip.2
      grind
  · intro t he
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right dc Rat.natCast_nonneg) (T.legal_guests t he)
  · intro y i j
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right dc Rat.natCast_nonneg) (T.masks y i j)
  · intro y z hy
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right dc Rat.natCast_nonneg) (T.two_paths y z hy)

end BHPT.TerminalMoments
