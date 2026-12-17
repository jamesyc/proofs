module
public import BHPT.TerminalWeightedMeans

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {J : TerminalDensities v g} {leaf : Request v g→Fin v→Rat} {c κ τ : Rat}

def closeStock (R : Graph v) (J : TerminalDensities v g) (y : Fin v) : Nat :=
  ((incidentTags R y).filter (fun t => !(J.far t.arc))).length

/-- The exact graph facts and sparse-near geometry obtained from the S
bulk. In the first (J) inequality only its x=z specialization is
needed by the binary terminal proof. -/
structure TerminalFrameCounts (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (c τ : Rat) : Prop where
  nodup : Q.Nodup
  guests : g≤2*v
  total : Q.length=R.edges.length
  legal_guests : ∀ t : EdgeTag v,t.1∈R.edges→c*(v:Rat)≤((guestsAt Q allow t).length:Rat)
  masks : ∀ y i j,c*(v:Rat)≤((commonTags R allow y i j).length:Rat)
  two_paths : ∀ y z,y≠z→c*(v:Rat)≤((retainedNeighbors R y z).length:Rat)
  far_symm : ∀ r,J.far r=J.far r.swap
  close : ∀ y,(closeStock R J y:Rat)≤τ*(v:Rat)

theorem terminal_density_range (L : IdealTerminalLaw Q J leaf c κ)
    (c0 : 0<c) (c1 : c≤1) (T : TerminalFrameCounts R Q allow J c τ)
    (t : EdgeTag v) (he : t.1∈R.edges) (i : Fin g) (legal : eligible Q allow t i=true) :
    (c^4/4)/(v:Rat)≤terminalNative Q allow J t i ∧
       terminalNative Q allow J t i≤1/((c^4/4)*(v:Rat)) :=
  terminal_native_range Q allow J c c0 c1 T.guests t i legal (T.legal_guests t he)
    (L.jointBounds (t.arc.1,i) t.arc.1 t.arc.2) (L.parentBounds (t.arc.1,i) t.arc.1)
    (L.physicalBounds t.arc.1 t.arc.2) (L.maskBounds i t.arc.2)

theorem unclipped_density_range (L : IdealTerminalLaw Q J leaf c κ)
    (c0 : 0<c) (c1 : c≤1) (T : TerminalFrameCounts R Q allow J c τ)
    (t : EdgeTag v) (he : t.1∈R.edges) (i : Fin g) (legal : eligible Q allow t i=true) :
    (c^4/4)/(v:Rat)≤terminalNative Q allow J.unclipped t i ∧
       terminalNative Q allow J.unclipped t i≤1/((c^4/4)*(v:Rat)) :=
  terminal_native_range Q allow J.unclipped c c0 c1 T.guests t i legal (T.legal_guests t he)
    (L.jointBounds (t.arc.1,i) t.arc.1 t.arc.2) (L.parentBounds (t.arc.1,i) t.arc.1)
    (L.physicalBounds t.arc.1 t.arc.2) (L.maskBounds i t.arc.2)

theorem native_and_unclipped_cap (L : IdealTerminalLaw Q J leaf c κ)
    (c0 : 0<c) (c1 : c≤1) (T : TerminalFrameCounts R Q allow J c τ)
    (t : EdgeTag v) (he : t.1∈R.edges) (i : Fin g) :
    (0≤terminalNative Q allow J t i ∧ terminalNative Q allow J t i≤1/((c^4/4)*(v:Rat))) ∧
    (0≤terminalNative Q allow J.unclipped t i ∧ terminalNative Q allow J.unclipped t i≤1/((c^4/4)*(v:Rat))) := by
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt t.arc.1.isLt)
  have p0 : 0<c^4/4 := Rat.mul_pos (Rat.pow_pos c0) (Rat.inv_pos.mpr (by decide))
  have lo : 0≤(c^4/4)/(v:Rat) := Rat.mul_nonneg (Rat.le_of_lt p0) (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  have hi : 0≤1/((c^4/4)*(v:Rat)) := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos p0 vp)))
  cases good : eligible Q allow t i
  · rw [terminal_native_zero _ _ _ _ _ good,terminal_native_zero _ _ _ _ _ good]
    exact ⟨⟨Rat.le_refl,hi⟩,⟨Rat.le_refl,hi⟩⟩
  · have a := terminal_density_range L c0 c1 T t he i good
    have b := unclipped_density_range L c0 c1 T t he i good
    exact ⟨⟨Rat.le_trans lo a.1,a.2⟩,⟨Rat.le_trans lo b.1,b.2⟩⟩

theorem far_unclipped_equal (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (t : EdgeTag v) (i : Fin g) (far : J.far t.arc=true) :
    terminalNative Q allow J t i=terminalNative Q allow J.unclipped t i := by
  unfold terminalNative TerminalDensities.unclipped
  split
  · simp
  · rfl

theorem clip_sum_bound (L : IdealTerminalLaw Q J leaf c κ)
    (c0 : 0<c) (c1 : c≤1) (T : TerminalFrameCounts R Q allow J c τ)
    (F : List (EdgeTag v)) (valid : ∀ t∈F,t.1∈R.edges) (i : Fin g) (v0 : 0<v)
    (near : (((F.filter (fun t => !(J.far t.arc))).length:Nat):Rat)≤τ*(v:Rat)) :
    Box ((F.map (fun t => terminalNative Q allow J t i)).sum-
      (F.map (fun t => terminalNative Q allow J.unclipped t i)).sum) (τ/(c^4/4)) := by
  let C := 1/((c^4/4)*(v:Rat))
  let p (t : EdgeTag v) := !(J.far t.arc)
  let a (t : EdgeTag v) := terminalNative Q allow J t i
  let b (t : EdgeTag v) := terminalNative Q allow J.unclipped t i
  have vp := Rat.natCast_pos.mpr v0
  have p0 : 0<c^4/4 := Rat.mul_pos (Rat.pow_pos c0) (Rat.inv_pos.mpr (by decide))
  have C0 : 0≤C := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos p0 vp)))
  have each t (ht : t∈F) : Box (a t-b t) (if p t then C else 0) := by
    cases far : J.far t.arc
    · have aa := native_and_unclipped_cap L c0 c1 T t (valid t ht) i
      have a0 : 0≤a t := aa.1.1
      have b0 : 0≤b t := aa.2.1
      have a1 : a t≤C := aa.1.2
      have b1 : b t≤C := aa.2.2
      simp only [p,far,Bool.not_false,ite_true]
      exact ⟨by grind,by grind⟩
    · have eq : a t=b t := far_unclipped_equal Q allow J t i far
      simp only [p,far,Bool.not_true,Bool.false_eq_true,ite_false,eq,Rat.sub_self]
      exact ⟨by grind,Rat.le_refl⟩
  have sum := sum_box F (fun t => a t-b t) (fun t => if p t then C else 0) each
  rw [rat_sum_map_sub,←sum_filter_as_ite,rat_sum_const] at sum
  have cap := Rat.mul_le_mul_of_nonneg_right near C0
  have eq : τ*(v:Rat)*C=τ/(c^4/4) := by
    dsimp [C]
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
    have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vp)
    grind
  rw [eq] at cap
  exact sum.weaken cap

theorem close_pair_positive (T : TerminalFrameCounts R Q allow J c τ)
    (c0 : 0<c) {t : EdgeTag v} (he : t.1∈R.edges) :
    0<(guestsAt Q allow t).length := by
  have p := Rat.mul_pos c0 (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt t.arc.1.isLt))
  have b := T.legal_guests t he
  exact Rat.natCast_pos.mp (by grind)

end BHPT.TerminalMoments
