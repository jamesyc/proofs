module
public import BHPT.BinaryAvailable

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

def nativeStock (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat)
    (key : AssignmentIndex v g→Bool) : Rat :=
  (((availableIndices R Q allow ω).filter key).map (fun t => nativeWeight a d t.1 t.2)).sum

theorem available_stock (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat) (x : Fin (ResourceCount v g)) :
    rowStock (initial (ticketHypergraph (availableTickets R Q allow ω))) x (availableWeight R Q allow ω a d)=
      nativeStock R Q allow ω a d (fun t => decide (x∈(assignmentTicket t).resources)) := by
  rw [nativeStock,sum_filter_as_ite]
  simp only [decide_eq_true_eq]
  exact pullback_ticket_row (availableIndices R Q allow ω) assignmentTicket (fun t => nativeWeight a d t.1 t.2) x

theorem native_row_request (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat) (q : Request v g) :
    rowStock (initial (ticketHypergraph (availableTickets R Q allow ω))) (requestCode q)
      (availableWeight R Q allow ω a d)=
      nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).request=q)) := by
  rw [available_stock]
  unfold nativeStock
  congr 2
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [Ticket.exact_request,eq_comm]

theorem native_row_arc (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat) (r : Directed v) :
    rowStock (initial (ticketHypergraph (availableTickets R Q allow ω))) (arcCode r g)
      (availableWeight R Q allow ω a d)=
      nativeStock R Q allow ω a d (fun t => decide (t.1.arc=r)) := by
  rw [available_stock]
  unfold nativeStock
  congr 2
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [Ticket.exact_arc,eq_comm,assignmentTicket,Ticket.edge,Prod.eta]

theorem native_row_slot (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat) (s : Fin g×Fin v) :
    rowStock (initial (ticketHypergraph (availableTickets R Q allow ω))) (slotCode s)
      (availableWeight R Q allow ω a d)=
      nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).slot=s)) := by
  rw [available_stock]
  unfold nativeStock
  congr 2
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [Ticket.exact_slot,eq_comm]

private theorem slot_weight_zero (a : EdgeTag v→Fin g→Rat) (d : Rat) (t : EdgeTag v) (i : Fin g)
    (zero : a t i=0) : nativeWeight a d t i=0 := by
  unfold nativeWeight Term.normalized
  change a t i/_=0
  simp [zero,Rat.div_def,Rat.zero_mul]

theorem valid_bit_true (a b : Bool) : validBit (some b) a=true ↔ a=b := by
  cases a <;> cases b <;> decide

private theorem sense_takes (ω : Address v g→Bool) (t : EdgeTag v) (i : Fin g) :
    (takes (nativeTerm a t i).dirBits ω=true) ↔ ω (.inl t.1)=t.2 := by
  simp only [nativeTerm,Term.dirBits,takes,List.all_cons,List.all_nil,Bool.and_true,valid_bit_true]

private theorem vacancy_takes (ω : Address v g→Bool) (t : EdgeTag v) (i : Fin g) :
    (takes (nativeTerm a t i).slotBits ω=true) ↔ reservation ω (i,t.arc.2)=false := by
  simp only [nativeTerm,Term.slotBits,takes,List.all_cons,List.all_nil,Bool.and_true,valid_bit_true,reservation]

private theorem request_takes (ω : Address v g→Bool) (t : EdgeTag v) (i : Fin g) :
    (takes (nativeTerm a t i).assignmentBits ω=true) ↔
      ω (.inl t.1)=t.2 ∧ reservation ω (i,t.arc.2)=false := by
  simp only [nativeTerm,Term.assignmentBits,takes,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true_iff,valid_bit_true,reservation]

theorem native_request_stock (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ω : Address v g→Bool) (y : Fin v) (i : Fin g) :
    nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).request=(y,i)))=
      score (nativeLocalTests L d0 d1 η1 (requestIndices R y i) (fun _ => indices_request_edge) .assignment) ω := by
  let k (t : AssignmentIndex v g) := decide ((assignmentTicket t).request=(y,i))
  let F := requestIndices R y i
  let p (t : AssignmentIndex v g) :=
    eligible Q allow t.1 t.2 && takes (nativeTerm a t.1 t.2).assignmentBits ω
  have E : ((availableIndices R Q allow ω).filter k).Perm (F.filter p) := by
    have h : F.Nodup := nodup_key_of_injective_on _ _ (incident_tags_nd R y) (fun _ _ eq => congrArg Prod.fst eq)
    apply (List.perm_ext_iff_of_nodup (((polarizedIndices_nd R ω).filter _).filter _) (h.filter _)).mpr
    intro t
    constructor
    · intro ht
      obtain ⟨hs,hyk⟩ := List.mem_filter.mp ht
      obtain ⟨pol,ok⟩ := List.mem_filter.mp hs
      have arc : (t.1.arc.1,t.2)=(y,i) := of_decide_eq_true hyk
      have hh := polarized_index_mem.mp pol
      have hi := Bool.and_eq_true_iff.mp ok
      have fr : t∈F := List.mem_map.mpr ⟨t.1,incident_tag_backward R y t.1 hh.1
        (congrArg Prod.fst arc),Prod.ext rfl (congrArg Prod.snd arc).symm⟩
      exact List.mem_filter.mpr ⟨fr,Bool.and_eq_true_iff.mpr ⟨hi.1,(request_takes ω t.1 t.2).mpr
          ⟨hh.2,by simpa using hi.2⟩⟩⟩
    · intro ht
      obtain ⟨hf,hp⟩ := List.mem_filter.mp ht
      have qp := Bool.and_eq_true_iff.mp hp
      obtain ⟨sense,unres⟩ := (request_takes ω t.1 t.2).mp qp.2
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨polarized_index_mem.mpr ⟨incident_tag_edge (t := z) hz,sense⟩,Bool.and_eq_true_iff.mpr
          ⟨qp.1,by simpa using unres⟩⟩,decide_eq_true (Prod.ext (incident_tag_tail hz) rfl)⟩
  unfold nativeStock
  rw [rat_sum_perm E,native_local_terms_score]
  rw [sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  cases h : eligible Q allow t.1 t.2
  · have zero := slot_weight_zero a d t.1 t.2 (L.zero _ _ h)
    simp [p,h,zero,Rat.zero_mul]
  · cases b : takes (nativeTerm a t.1 t.2).assignmentBits ω <;>
      simp [LocalRead.bits,p,h,b,indicator,Rat.mul_zero,Rat.mul_one]

theorem native_direction_stock (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ω : Address v g→Bool) (t : EdgeTag v) (he : t.1∈R.edges) (sense : ω (.inl t.1)=t.2) :
    nativeStock R Q allow ω a d (fun r => decide (r.1.arc=t.arc))=
      score (nativeLocalTests L d0 d1 η1 (directionIndices t g) (fun _ => indices_direction_edge he) .direction) ω := by
  let k (r : AssignmentIndex v g) := decide (r.1.arc=t.arc)
  let F := directionIndices t g
  let p (r : AssignmentIndex v g) := eligible Q allow r.1 r.2 &&
    takes (nativeTerm a r.1 r.2).slotBits ω
  have E : ((availableIndices R Q allow ω).filter k).Perm (F.filter p) := by
    have h : F.Nodup := nodup_key_of_injective_on _ _ (List.nodup_finRange g) (fun _ _ eq => congrArg Prod.snd eq)
    apply (List.perm_ext_iff_of_nodup (((polarizedIndices_nd R ω).filter _).filter _) (h.filter _)).mpr
    intro r
    constructor
    · intro h
      obtain ⟨hr,heq⟩ := List.mem_filter.mp h
      obtain ⟨pr,ok⟩ := List.mem_filter.mp hr
      have e : r.1=t := EdgeTag.arc_inj (of_decide_eq_true heq)
      have hi := Bool.and_eq_true_iff.mp ok
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r.2,List.mem_finRange _,Prod.ext e.symm rfl⟩,
        Bool.and_eq_true_iff.mpr ⟨hi.1,(vacancy_takes ω r.1 r.2).mpr (by simpa using hi.2)⟩⟩
    · intro h
      obtain ⟨hr,ready⟩ := List.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      have yes := Bool.and_eq_true_iff.mp ready
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨polarized_index_mem.mpr ⟨he,sense⟩,
        Bool.and_eq_true_iff.mpr ⟨yes.1,by simpa using (vacancy_takes ω t i).mp yes.2⟩⟩,
        decide_eq_true rfl⟩
  unfold nativeStock
  rw [rat_sum_perm E,native_local_terms_score,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  cases h : eligible Q allow r.1 r.2
  · have zero := slot_weight_zero a d r.1 r.2 (L.zero _ _ h)
    simp [p,h,zero,Rat.zero_mul]
  · cases b : takes (nativeTerm a r.1 r.2).slotBits ω <;>
      simp [LocalRead.bits,p,h,b,indicator,Rat.mul_zero,Rat.mul_one]

theorem native_slot_stock (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (ω : Address v g→Bool) (i : Fin g) (x : Fin v) :
    nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).slot=(i,x)))=
      if reservation ω (i,x) then 0 else
        score (nativeLocalTests L d0 d1 η1 (slotIndices R x i) (fun _ => indices_slot_edge) .slot) ω := by
  let k (t : AssignmentIndex v g) := decide ((assignmentTicket t).slot=(i,x))
  let F := slotIndices R x i
  let p (t : AssignmentIndex v g) := eligible Q allow t.1 t.2 &&
    takes (nativeTerm a t.1 t.2).dirBits ω
  let A := (availableIndices R Q allow ω).filter k
  have tail {t : EdgeTag v} (ht : t∈incidentTags R x) : t.flip.arc.2=x := by
    rw [EdgeTag.arc_flip]
    exact incident_tag_tail ht
  have f {t u : EdgeTag v} (eq : t.flip=u.flip) : t=u := by
    have h := congrArg EdgeTag.flip eq
    simpa only [EdgeTag.flip,Bool.not_not,Prod.eta] using h
  cases free : reservation ω (i,x)
  · rw [ite_eq_right (by decide : ¬false=true)]
    have E : A.Perm (F.filter p) := by
      have nd : F.Nodup := nodup_key_of_injective_on _ _ (incident_tags_nd R x) (fun _ _ eq => f (congrArg Prod.fst eq))
      apply (List.perm_ext_iff_of_nodup (((polarizedIndices_nd R ω).filter _).filter _) (nd.filter _)).mpr
      intro t
      constructor
      · intro ht
        obtain ⟨hs,hx⟩ := List.mem_filter.mp ht
        obtain ⟨pol,ok⟩ := List.mem_filter.mp hs
        have ex : (t.2,t.1.arc.2)=(i,x) := of_decide_eq_true hx
        have dir := polarized_index_mem.mp pol
        have w : t.1.flip.arc.1=x := by rw [EdgeTag.arc_flip]; exact congrArg Prod.snd ex
        have ff : t.1.flip.flip=t.1 := by
          simp only [EdgeTag.flip,Bool.not_not,Prod.eta]
        have fr : t∈F := List.mem_map.mpr ⟨t.1.flip,incident_tag_backward R x t.1.flip dir.1 w,
          Prod.ext ff (congrArg Prod.fst ex).symm⟩
        exact List.mem_filter.mpr ⟨fr,Bool.and_eq_true_iff.mpr
          ⟨(Bool.and_eq_true_iff.mp ok).1,(sense_takes ω t.1 t.2).mpr dir.2⟩⟩
      · intro ht
        obtain ⟨hf,hp⟩ := List.mem_filter.mp ht
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
        have qp := Bool.and_eq_true_iff.mp hp
        have sense := (sense_takes ω z.flip i).mp qp.2
        have tail' := tail hz
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr
          ⟨polarized_index_mem.mpr ⟨incident_tag_edge (t := z) hz,sense⟩,Bool.and_eq_true_iff.mpr
            ⟨qp.1,by simp [tail',free]⟩⟩,decide_eq_true (Prod.ext rfl tail')⟩
    unfold nativeStock
    rw [rat_sum_perm E,native_local_terms_score,sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    cases h : eligible Q allow t.1 t.2
    · have zero := slot_weight_zero a d t.1 t.2 (L.zero _ _ h)
      simp [p,h,zero,Rat.zero_mul]
    · cases b : takes (nativeTerm a t.1 t.2).dirBits ω <;>
        simp [LocalRead.bits,p,h,b,indicator,Rat.mul_zero,Rat.mul_one]
  · rw [ite_eq_left rfl]
    have nil : A=[] := List.eq_nil_iff_forall_not_mem.mpr (fun t ht => by
      obtain ⟨h,e⟩ := List.mem_filter.mp ht
      have q : (t.2,t.1.arc.2)=(i,x) := of_decide_eq_true e
      have h' : reservation ω (t.2,t.1.arc.2)=false := by simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2
      change reservation ω (t.2,t.1.arc.2)=false at h'
      rw [q,free] at h'
      cases h')
    change (A.map _).sum=0
    rw [nil]
    rfl

end BHPT.TerminalMoments
