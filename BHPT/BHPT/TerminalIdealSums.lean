module
public import BHPT.TerminalITable

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

def slotTarget (Q : List (Request v g)) (leaf : Request v g→Fin v→Rat)
    (i : Fin g) (z : Fin v) : Rat :=
  (((Q.filter (fun q => decide (q.2=i))).map (fun q => leaf q z/(v:Rat)))).sum

/-- Ideal row/column identities established by the two-sided tree
Markov law before embedding. These identities involve the fixed
density arrays only, not a realized residual graph. -/
structure IdealTerminalLaw (Q : List (Request v g)) (J : TerminalDensities v g)
    (leaf : Request v g→Fin v→Rat) (c κ : Rat) : Prop where
  jointBounds : ∀ q y z,c≤J.joint q (y,z) ∧ J.joint q (y,z)≤c⁻¹
  parentBounds : ∀ q y,c≤J.parent q y ∧ J.parent q y≤c⁻¹
  physicalBounds : ∀ y z,c≤J.physical (y,z) ∧ J.physical (y,z)≤c⁻¹
  maskBounds : ∀ i z,c≤J.mask i z ∧ J.mask i z≤c⁻¹
  rowIdentity : ∀ q y,((List.finRange v).map (fun z => J.joint q (y,z))).sum=(v:Rat)*J.parent q y
  colIdentity : ∀ q z,((List.finRange v).map (fun y => J.joint q (y,z))).sum=(v:Rat)*leaf q z
  symmetric : ∀ y z,J.physical (y,z)=J.physical (z,y)
  symMass : ∀ y z,y≠z →
    (Q.map (fun q => J.joint q (y,z)+J.joint q (z,y))).sum=
      ((v:Rat)-1)*(v:Rat)*J.physical (y,z)
  maskIdentity : ∀ i z,J.mask i z=slotTarget Q leaf i z+κ
  slotCap : ∀ i z,0≤slotTarget Q leaf i z ∧ slotTarget Q leaf i z≤1

variable {Q : List (Request v g)} {J : TerminalDensities v g}
variable {leaf : Request v g→Fin v→Rat} {c κ : Rat}

theorem coefficient_cancel (P L G W : Rat) (P0 : 0<P) (L0 : 0<L) (G0 : 0<G) :
    L*G*(W/(P*L*G))=W/P ∧ P*G*(W/(P*L*G))=W/L ∧ P*L*(W/(P*L*G))=W/G := by
  have p := Rat.mul_inv_cancel P (Rat.ne_of_gt P0)
  have l := Rat.mul_inv_cancel L (Rat.ne_of_gt L0)
  have g := Rat.mul_inv_cancel G (Rat.ne_of_gt G0)
  simp only [Rat.div_def,Rat.inv_mul_rev]
  exact ⟨by grind,by grind,by grind⟩

theorem ideal_request_identity (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c)
    (q : Request v g) :
    idealRequestTest J q (fun z => J.coefficient q q.1 z)=(v:Rat) := by
  let g := J.parent q q.1
  have gz : 0<g := by have b := (L.parentBounds q q.1).1; dsimp [g]; grind
  have E z : J.physical (q.1,z)*J.mask q.2 z*J.coefficient q q.1 z =
      g⁻¹*J.joint q (q.1,z) := by
    have b := (L.physicalBounds q.1 z).1
    have d := (L.maskBounds q.2 z).1
    have h := (coefficient_cancel g (J.physical (q.1,z)) (J.mask q.2 z) (J.joint q (q.1,z))
      gz (by grind) (by grind)).1
    exact h.trans (by rw [Rat.div_def,Rat.mul_comm])
  rw [idealRequestTest,List.map_congr_left (fun z _ => E z),rat_sum_map_scale,L.rowIdentity]
  have e := Rat.inv_mul_cancel g (Rat.ne_of_gt gz)
  change g⁻¹*((v:Rat)*g)=(v:Rat)
  grind

def idealDirectionMass (Q : List (Request v g)) (J : TerminalDensities v g) (t : EdgeTag v) : Rat :=
  (Q.map (fun q => J.joint q t.arc)).sum/((v:Rat)*(v:Rat)*J.physical t.arc)

theorem ideal_direction_identity (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c) (t : EdgeTag v) :
    idealDirectionTest Q J t (fun q => J.coefficient q t.arc.1 t.arc.2)/(v:Rat)=
      idealDirectionMass Q J t := by
  let y := t.arc.1
  let z := t.arc.2
  let b := J.physical (y,z)
  have bz : 0<b := by have h := (L.physicalBounds y z).1; dsimp [b]; grind
  have eq q : J.parent q y*J.mask q.2 z*J.coefficient q y z/(v:Rat) =
    ((b*(v:Rat))⁻¹)*J.joint q (y,z) := by
    have p := (L.parentBounds q y).1
    have k := (L.maskBounds q.2 z).1
    have d := (coefficient_cancel (J.parent q y) b (J.mask q.2 z) (J.joint q (y,z))
      (by grind) bz (by grind)).2.1
    change J.parent q y*J.mask q.2 z*(J.joint q (y,z)/(J.parent q y*b*J.mask q.2 z))/_=_
    rw [d]
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  unfold idealDirectionTest idealDirectionMass
  rw [List.map_congr_left (fun q _ => eq q),rat_sum_map_scale]
  change _=(Q.map fun q => J.joint q (y,z)).sum/((v:Rat)*(v:Rat)*b)
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem ideal_direction_conservation (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c)
    (t : EdgeTag v) :
    idealDirectionMass Q J t+idealDirectionMass Q J t.flip=1-(v:Rat)⁻¹ := by
  let y := t.arc.1
  let z := t.arc.2
  have v0 := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have pb := (L.physicalBounds y z).1
  have b : 0<J.physical (y,z) := by grind
  have p0 : 0<(v:Rat)*(v:Rat)*J.physical (y,z) := Rat.mul_pos (Rat.mul_pos v0 v0) b
  unfold idealDirectionMass
  rw [EdgeTag.arc_flip]
  change (Q.map fun q => J.joint q (y,z)).sum/((v:Rat)*(v:Rat)*J.physical (y,z))+
    (Q.map fun q => J.joint q (z,y)).sum/((v:Rat)*(v:Rat)*J.physical (z,y))=_
  rw [←L.symmetric y z]
  have E : ∀ A B : Rat, A/((v:Rat)*(v:Rat)*J.physical (y,z))+
      B/((v:Rat)*(v:Rat)*J.physical (y,z))=
      (A+B)/((v:Rat)*(v:Rat)*J.physical (y,z)) := by intro a b; simp only [Rat.div_def]; grind
  rw [E,←rat_sum_map_add,L.symMass y z (directed_loopless t.1 t.2)]
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt v0)
  have e : (1-(v:Rat)⁻¹)*(v:Rat)=(v:Rat)-1 := by grind
  have num : ((v:Rat)-1)*(v:Rat)*J.physical (y,z)=
      (1-(v:Rat)⁻¹)*((v:Rat)*(v:Rat)*J.physical (y,z)) := by
    rw [←e,Rat.mul_assoc,Rat.mul_assoc,Rat.mul_assoc (v:Rat) (v:Rat) (J.physical (y,z))]
  rw [num]
  exact Rat.mul_div_cancel (Rat.ne_of_gt p0)

theorem ideal_slot_identity (L : IdealTerminalLaw Q J leaf c κ) (c0 : 0<c)
    (i : Fin g) (z : Fin v) :
    idealSlotTest Q J i z (fun q y => J.coefficient q y z)/(v:Rat)=
      slotTarget Q leaf i z/J.mask i z := by
  let b := J.mask i z
  have vb := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt)
  have bb : 0<b := by have h := (L.maskBounds i z).1; dsimp [b]; grind
  let T := Q.filter (fun q => decide (q.2=i))
  have E q (hq : q∈T) : ((List.finRange v).map (fun y =>
      J.parent q y*J.physical (y,z)*J.coefficient q y z/(v:Rat))).sum=
      b⁻¹*leaf q z := by
    have qi : q.2=i := of_decide_eq_true (List.mem_filter.mp hq).2
    have e y : J.parent q y*J.physical (y,z)*J.coefficient q y z/(v:Rat)=
        (b*(v:Rat))⁻¹*J.joint q (y,z) := by
      have x := (L.parentBounds q y).1
      have o := (L.physicalBounds y z).1
      have j := (L.maskBounds q.2 z).1
      have k := (coefficient_cancel (J.parent q y) (J.physical (y,z)) (J.mask q.2 z)
        (J.joint q (y,z)) (by grind) (by grind) (by grind)).2.2
      unfold TerminalDensities.coefficient
      rw [k,qi]
      change J.joint q (y,z)/b/(v:Rat)=_
      simp only [Rat.div_def,Rat.inv_mul_rev]
      grind
    rw [List.map_congr_left (fun y _ => e y),rat_sum_map_scale,L.colIdentity]
    have iv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vb)
    simp only [Rat.inv_mul_rev]
    grind
  unfold idealSlotTest slotTarget
  change ((T.map (fun q => _)).sum)/(v:Rat)=((T.map (fun q => leaf q z/(v:Rat))).sum)/b
  rw [List.map_congr_left E,rat_sum_map_scale]
  simp only [Rat.div_def]
  have eq : (T.map fun q => leaf q z*(v:Rat)⁻¹).sum=(v:Rat)⁻¹*(T.map (fun q => leaf q z)).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    exact Rat.mul_comm ..
  rw [eq]
  grind

theorem ideal_slot_gap (L : IdealTerminalLaw Q J leaf c κ) (κ0 : 0<κ) (i : Fin g) (z : Fin v) :
    slotTarget Q leaf i z/J.mask i z≤1/(1+κ) := by
  rw [L.maskIdentity]
  let b := slotTarget Q leaf i z
  obtain ⟨b0,b1⟩ := L.slotCap i z
  have z0 : 0<b+κ := by grind
  have w0 : 0<1+κ := by grind
  apply Rat.le_of_mul_le_mul_right _ z0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt z0)]
  apply Rat.le_of_mul_le_mul_right _ w0
  have c := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt w0)
  have m := Rat.mul_le_mul_of_nonneg_right b1 (Rat.le_of_lt κ0)
  change b*(1+κ)≤(1/(1+κ))*(b+κ)*(1+κ)
  have eq : (1/(1+κ))*(b+κ)*(1+κ)=((1/(1+κ))*(1+κ))*(b+κ) := by
    rw [Rat.mul_assoc,Rat.mul_comm (b+κ),←Rat.mul_assoc]
  rw [eq,c,Rat.one_mul,Rat.mul_add,Rat.mul_one]
  exact Rat.add_le_add_left.mpr (by simpa only [Rat.one_mul] using m)

end BHPT.TerminalMoments
