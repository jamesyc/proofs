module
public import BHPT.BinaryArcScores

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

theorem arc_stability {A : List (Directed v)} {D : Fin v→Nat} {H F : Nat}
    (B : Orientation.Repair A D H F) (nd : A.Nodup) (x : Fin v) (f : Directed v→Rat)
    (C : Rat) (c0 : 0≤C) (bounds : ∀ r,0≤f r ∧ f r≤C)
    (support : ∀ r,r.1≠x→r.2≠x→f r=0) :
    Box (Orientation.weightedScore B.arcs f-Orientation.weightedScore A f) (C*((H+2*F:Nat):Rat)) := by
  apply B.rational_score_stability nd x f C c0
  intro e _
  cases h : Orientation.attached x e
  · have no : ¬(e.1=x ∨ e.2=x) := of_decide_eq_false h
    have ne : e.1≠x ∧ e.2≠x := ⟨fun q => no (.inl q),fun q => no (.inr q)⟩
    rw [ite_eq_right (by decide : ¬false=true),support e ne.1 ne.2,support e.swap ne.2 ne.1]
    change Box (0-0) 0
    rw [Rat.sub_self]
    exact ⟨by grind,Rat.le_refl⟩
  · rw [ite_eq_left rfl]
    have h₁ := bounds e
    have h₂ := bounds e.swap
    exact ⟨by grind,by grind⟩

theorem weightedScore_perm (A B : List (Directed v)) (h : A.Perm B) (f : Directed v→Rat) :
    Orientation.weightedScore A f=Orientation.weightedScore B f :=
  rat_sum_perm h f

theorem witness_arc_cap (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (reserve : Fin g×Fin v→Bool) (task : Ticket v g) (r : Directed v) :
    0≤witnessArc R allow reserve a d task r ∧ witnessArc R allow reserve a d task r≤2*(4/(d*d*d)) := by
  let w (j : Fin g) := if supportedTicket allow reserve task ⟨r.1,j,r.2⟩ then
    arcWeight R allow reserve a d r j else 0
  have v0 := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt r.1.isLt)
  let M := 4/(d*d*d)
  have m0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  have cap0 : 0≤M/(v:Rat) := Rat.mul_nonneg m0 (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  have b j : 0≤w j ∧ w j≤M/(v:Rat) := by
    unfold w
    split
    · exact arc_weight_bound L d0 d1 η1 reserve r j
    · exact ⟨Rat.le_refl,cap0⟩
  refine ⟨sum_nonneg (List.finRange g) w (fun j _ => (b j).1),?_⟩
  have h := rat_sum_map_le (List.finRange g) w (fun _ => M/(v:Rat)) (fun j _ => (b j).2)
  rw [rat_sum_const,List.length_finRange] at h
  have gcap : (g:Rat)≤2*(v:Rat) := by exact_mod_cast L.guest_size
  have more := Rat.mul_le_mul_of_nonneg_right gcap cap0
  have iv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
  have e : 2*(v:Rat)*(M/(v:Rat))=2*M := by
    simp only [Rat.div_def]
    grind
  rw [e] at more
  exact Rat.le_trans h more

theorem witness_arc_zero (reserve : Fin g×Fin v→Bool) (task : Ticket v g) (r : Directed v)
    (neq : r.1≠task.tail) : witnessArc R allow reserve a d task r=0 := by
  unfold witnessArc
  have no j : supportedTicket allow reserve task ⟨r.1,j,r.2⟩=false := by
    cases h : supportedTicket allow reserve task ⟨r.1,j,r.2⟩
    · rfl
    · exact False.elim (neq ((supportedTicket_iff _ _ _ _).mp h).1)
  simp only [no,Bool.false_eq_true,ite_false,rat_sum_const,Rat.mul_zero]

theorem corrected_request_drift (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ω : Address v g→Bool) {D H F} (B : Orientation.Repair (sampleArcs R ω) D H F) (y : Fin v) (i : Fin g) :
    Box (nativeStock R Q allow (correctedCoins ω B.flipped) a d (fun t => decide ((assignmentTicket t).request=(y,i)))-
      nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).request=(y,i))))
      (4/(d*d*d)/(v:Rat)*((H+2*F:Nat):Rat)) := by
  rw [native_request_arcs L,native_request_arcs L]
  have e : reservation (correctedCoins ω B.flipped)=reservation ω := rfl
  rw [e,weightedScore_perm _ _ (corrected_agrees ω B)]
  let C := 4/(d*d*d)/(v:Rat)
  have c0 := (arc_weight_bound L d0 d1 η1 (reservation ω) (y,y) i).2
  have c0' := Rat.le_trans (arc_weight_bound L d0 d1 η1 (reservation ω) (y,y) i).1 c0
  exact arc_stability B (sample_arcs_nd R ω) y _ C c0'
    (fun r => by unfold requestArc; split; exact arc_weight_bound L d0 d1 η1 _ _ _; exact ⟨Rat.le_refl,c0'⟩)
    (fun r h _ => by simp [requestArc,h])

theorem corrected_slot_drift (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ω : Address v g→Bool) {D H F} (B : Orientation.Repair (sampleArcs R ω) D H F) (i : Fin g) (x : Fin v) :
    Box (nativeStock R Q allow (correctedCoins ω B.flipped) a d (fun t => decide ((assignmentTicket t).slot=(i,x)))-
      nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).slot=(i,x))))
      (4/(d*d*d)/(v:Rat)*((H+2*F:Nat):Rat)) := by
  rw [native_slot_arcs L,native_slot_arcs L]
  have e : reservation (correctedCoins ω B.flipped)=reservation ω := rfl
  rw [e,weightedScore_perm _ _ (corrected_agrees ω B)]
  let C := 4/(d*d*d)/(v:Rat)
  have ps := arc_weight_bound L d0 d1 η1 (reservation ω) (x,x) i
  have c0 := Rat.le_trans ps.1 ps.2
  exact arc_stability B (sample_arcs_nd R ω) x _ C c0
    (fun r => by unfold slotArc; split; exact arc_weight_bound L d0 d1 η1 _ _ _; exact ⟨Rat.le_refl,c0⟩)
    (fun r _ h => by simp [slotArc,h])

theorem corrected_witness_drift (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ω : Address v g→Bool) {D H F} (B : Orientation.Repair (sampleArcs R ω) D H F)
    (task : Ticket v g) :
    Box (((v:Rat)⁻¹)*(nativeStock R Q allow (correctedCoins ω B.flipped) a d
      (fun t => supportedTicket allow (reservation ω) task (assignmentTicket t))-
      nativeStock R Q allow ω a d (fun t => supportedTicket allow (reservation ω) task (assignmentTicket t))))
      (2*(4/(d*d*d))/(v:Rat)*((H+2*F:Nat):Rat)) := by
  have e : reservation (correctedCoins ω B.flipped)=reservation ω := rfl
  rw [←e] at ⊢
  -- Re-express the identical reservation bits in the first stock only.
  rw [native_witness_arcs L]
  rw [e,native_witness_arcs L,weightedScore_perm _ _ (corrected_agrees ω B)]
  let C := 2*(4/(d*d*d))
  have ps := witness_arc_cap L d0 d1 η1 (reservation ω) task (task.tail,task.tail)
  have h := arc_stability B (sample_arcs_nd R ω) task.tail _ C (Rat.le_trans ps.1 ps.2)
    (witness_arc_cap L d0 d1 η1 (reservation ω) task)
    (fun r h _ => witness_arc_zero (reservation ω) task r h)
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt task.tail.isLt)
  have q0 := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have h' := (Box.abs_self ((v:Rat)⁻¹)).mul h
  rw [Rat.abs_of_nonneg q0] at h'
  dsimp [C] at h'
  have fg : ((v:Rat)⁻¹)*(2*(4/(d*d*d))*((H+2*F:Nat):Rat))=
      2*(4/(d*d*d))/(v:Rat)*((H+2*F:Nat):Rat) := by simp only [Rat.div_def]; grind
  rwa [fg] at h'

end BHPT.TerminalMoments
