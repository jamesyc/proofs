module
public import BHPT.BinaryExactWitness
public import BHPT.BinaryCorrectedSample

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

theorem tag_is_adj {t : EdgeTag v} (he : t.1∈R.edges) : R.Adj t.arc.1 t.arc.2 := by
  obtain ⟨e,b⟩ := t
  refine ⟨e,he,?_⟩
  cases b
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

noncomputable def arcWeight (R : Graph v) (allow reserve : Fin g×Fin v→Bool)
    (a : EdgeTag v→Fin g→Rat) (d : Rat) (r : Directed v) (i : Fin g) : Rat := by
  classical
  exact if allow (i,r.2) && !(reserve (i,r.2)) then
    if h : R.Adj r.1 r.2 then nativeWeight a d (neighborTag R r.1 r.2 h) i else 0
    else 0

theorem arc_weight_formula (R : Graph v) (allow reserve : Fin g×Fin v→Bool)
    (a : EdgeTag v→Fin g→Rat) (d : Rat) {t : EdgeTag v} (he : t.1∈R.edges) (i : Fin g) :
    arcWeight R allow reserve a d t.arc i=
      if allow (i,t.arc.2) && !(reserve (i,t.arc.2)) then nativeWeight a d t i else 0 := by
  unfold arcWeight
  classical
  split
  · rw [dite_eq_left (tag_is_adj he)]
    have h : neighborTag R t.arc.1 t.arc.2 (tag_is_adj he)=t := EdgeTag.arc_inj
      ((neighborTag_arc _ _ _ _).trans (Prod.eta _))
    rw [h]
  · rfl

theorem arc_weight_bound (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (reserve : Fin g×Fin v→Bool) (r : Directed v) (i : Fin g) :
    0≤arcWeight R allow reserve a d r i ∧ arcWeight R allow reserve a d r i≤(4/(d*d*d))/(v:Rat) := by
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt r.1.isLt)
  have c0 : 0≤(4/(d*d*d))/(v:Rat) := Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos d0 d0) d0))))
    (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  unfold arcWeight
  split
  · split
    · next h =>
      have he := incident_tag_edge (neighborTag_mem R r.1 r.2 h)
      exact ⟨native_weight_nonneg L d0 d1 η1 he i,native_weight_bound L d0 d1 η1 he i⟩
    · exact ⟨Rat.le_refl,c0⟩
  · exact ⟨Rat.le_refl,c0⟩

private theorem sum_flatMap_map (L : List α) (f : α→List β) (w : β→Rat) :
    ((L.flatMap f).map w).sum=(L.map (fun x => ((f x).map w).sum)).sum := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

/-- Exact stock as a per-physical-arc score with one unchanged
reservation field. All loss or gain after an orientation switch is
therefore charged to the actual reversed edge. -/
theorem native_arc_score (L : NativeBinary R Q allow a d η) (ω : Address v g→Bool)
    (k : Directed v→Fin g→Bool) :
    nativeStock R Q allow ω a d (fun t => k t.1.arc t.2)=
      Orientation.weightedScore (sampleArcs R ω) (fun r =>
        ((List.finRange g).map (fun i => if k r i then arcWeight R allow (reservation ω) a d r i else 0)).sum) := by
  unfold nativeStock availableIndices
  rw [List.filter_filter,sum_filter_as_ite]
  unfold Orientation.weightedScore polarizedIndices sampleArcs polarized
  rw [List.flatMap_map,sum_flatMap_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let t : EdgeTag v := (e,ω (.inl e))
  change (if k t.arc i && assignmentAccepts Q allow ω (t,i) then nativeWeight a d t i else 0)=
      if k t.arc i then arcWeight R allow (reservation ω) a d t.arc i else 0
  rw [arc_weight_formula R allow (reservation ω) a d he i]
  by_cases h : (t.arc.1,i)∈Q
  · cases hk : k t.arc i <;> cases hl : allow (i,t.arc.2) <;> cases hf : reservation ω (i,t.arc.2) <;>
      simp [assignmentAccepts,eligible,h,hl,hf]
  · have e : eligible Q allow t i=false := by simp [eligible,h]
    have z : nativeWeight a d t i=0 := by
      unfold nativeWeight Term.normalized
      change a t i/_=0
      rw [L.zero t i e]
      simp [Rat.div_def,Rat.zero_mul]
    simp [z]

theorem finRat_pick (g : Nat) (i : Fin g) (f : Fin g→Rat) :
    ((List.finRange g).map (fun j => if j=i then f j else 0)).sum=f i := by
  have h : ((List.finRange g).filter (fun j => decide (j=i))).Perm [i] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr (by intro j; simp)
  have q := sum_filter_as_ite (List.finRange g) (fun j => decide (j=i)) f
  simp only [decide_eq_true_eq] at q
  rw [←q,rat_sum_perm h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

noncomputable def requestArc (R : Graph v) (allow reserve : Fin g×Fin v→Bool)
    (a : EdgeTag v→Fin g→Rat) (d : Rat) (y : Fin v) (i : Fin g) (r : Directed v) : Rat :=
  if r.1=y then arcWeight R allow reserve a d r i else 0

noncomputable def slotArc (R : Graph v) (allow reserve : Fin g×Fin v→Bool)
    (a : EdgeTag v→Fin g→Rat) (d : Rat) (i : Fin g) (x : Fin v) (r : Directed v) : Rat :=
  if r.2=x then arcWeight R allow reserve a d r i else 0

noncomputable def witnessArc (R : Graph v) (allow reserve : Fin g×Fin v→Bool)
    (a : EdgeTag v→Fin g→Rat) (d : Rat) (task : Ticket v g) (r : Directed v) : Rat :=
  ((List.finRange g).map (fun j =>
    if supportedTicket allow reserve task ⟨r.1,j,r.2⟩ then arcWeight R allow reserve a d r j else 0)).sum

theorem native_request_arcs (L : NativeBinary R Q allow a d η) (ω : Address v g→Bool) (y : Fin v) (i : Fin g) :
    nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).request=(y,i)))=
      Orientation.weightedScore (sampleArcs R ω) (requestArc R allow (reservation ω) a d y i) := by
  change nativeStock R Q allow ω a d (fun t => decide ((t.1.arc.1,t.2)=(y,i)))=_
  rw [native_arc_score L ω (fun r j => decide ((r.1,j)=(y,i)))]
  unfold Orientation.weightedScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  by_cases h : r.1=y
  · simp only [requestArc,h,ite_true,Prod.mk.injEq,true_and,decide_eq_true_eq]
    exact finRat_pick g i (fun j => arcWeight R allow (reservation ω) a d r j)
  · simp [requestArc,h,rat_sum_const,Rat.mul_zero]

theorem native_slot_arcs (L : NativeBinary R Q allow a d η) (ω : Address v g→Bool) (i : Fin g) (x : Fin v) :
    nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).slot=(i,x)))=
      Orientation.weightedScore (sampleArcs R ω) (slotArc R allow (reservation ω) a d i x) := by
  change nativeStock R Q allow ω a d (fun t => decide ((t.2,t.1.arc.2)=(i,x)))=_
  rw [native_arc_score L ω (fun r j => decide ((j,r.2)=(i,x)))]
  unfold Orientation.weightedScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  by_cases h : r.2=x
  · simp only [slotArc,h,ite_true,Prod.mk.injEq,and_true,decide_eq_true_eq]
    exact finRat_pick g i (fun j => arcWeight R allow (reservation ω) a d r j)
  · simp [slotArc,h,rat_sum_const,Rat.mul_zero]

theorem native_witness_arcs (L : NativeBinary R Q allow a d η) (ω : Address v g→Bool) (task : Ticket v g) :
    nativeStock R Q allow ω a d (fun t => supportedTicket allow (reservation ω) task (assignmentTicket t))=
      Orientation.weightedScore (sampleArcs R ω) (witnessArc R allow (reservation ω) a d task) :=
  native_arc_score L ω (fun r j => supportedTicket allow (reservation ω) task ⟨r.1,j,r.2⟩)

end BHPT.TerminalMoments
