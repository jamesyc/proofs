module
public import BHPT.BinaryReference
public import BHPT.BinaryNativeWeights
public import BHPT.BinaryOrientationTests

@[expose] public section

namespace BHPT.Binary

open Nibble Coins

theorem finRange_reindex (L : List α) : ((List.finRange L.length).map fun i => L[i])=L := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_finRange]

/-- No rows refer to copied or padded tickets. At the initial state the
weighted token score is exactly the indexed sum over its true supports. -/
theorem pullback_ticket_row {v g : Nat} (L : List α) (tag : α→Ticket v g) (w : α→Rat)
    (x : Fin (ResourceCount v g)) :
    rowStock (initial (ticketHypergraph (L.map tag))) x
      (fun e => w (L[e.val]'(by simpa only [List.length_map] using e.isLt)))=
      (L.map (fun t => if x∈(tag t).resources then w t else 0)).sum := by
  let T := L.map tag
  let f (e : Fin T.length) := w (L[e.val]'(by simpa only [T,List.length_map] using e.isLt))
  change rowStock (initial (ticketHypergraph T)) x f=_
  have E : tracked (initial (ticketHypergraph T)) x=
      (List.finRange T.length).filter (fun e => decide (x∈(tag (L[e.val]'(by simpa only [T,List.length_map]
        using e.isLt))).resources)) := by
    apply List.filter_congr
    intro e he
    apply Bool.eq_iff_iff.mpr
    simp [touching,initial,ticketHypergraph,T,List.any_eq_true]
  unfold rowStock
  rw [E,sum_filter_as_ite]
  let h (t : α) := if x∈(tag t).resources then w t else 0
  have B : ((List.finRange T.length).map (fun e => L[e.val]'(by simpa only [T,List.length_map] using e.isLt)))=L := by
    apply List.ext_getElem
    · simp [T]
    · intro i h₁ h₂
      simp [List.getElem_finRange]
  have G : (fun e : Fin T.length => if decide (x∈(tag (L[e.val]'(by simpa only [T,List.length_map]
      using e.isLt))).resources) then f e else 0)=
      h ∘ (fun e : Fin T.length => L[e.val]'(by simpa only [T,List.length_map] using e.isLt)) := by
    funext e
    simp [h,f]
  rw [G,←List.map_map,B]

end BHPT.Binary

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

abbrev AssignmentIndex (v g : Nat) := EdgeTag v×Fin g

def assignmentTicket (t : AssignmentIndex v g) : Ticket v g := ⟨t.1.arc.1,t.2,t.1.arc.2⟩

theorem assignment_ticket_inj {s t : AssignmentIndex v g} (h : assignmentTicket s=assignmentTicket t) :
    s=t :=
  Prod.ext (EdgeTag.arc_inj (congrArg Ticket.edge h)) (congrArg Ticket.guest h)

def polarized (R : Graph v) (ω : Address v g→Bool) : List (EdgeTag v) :=
  R.edges.map (fun e => (e,ω (.inl e)))

def polarizedIndices (R : Graph v) (ω : Address v g→Bool) : List (AssignmentIndex v g) :=
  (polarized R ω).flatMap (fun t => (List.finRange g).map (fun i => (t,i)))

def reservation (ω : Address v g→Bool) : Fin g×Fin v→Bool := fun j => ω (.inr j)

def assignmentAccepts (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (t : AssignmentIndex v g) : Bool :=
  eligible Q allow t.1 t.2 && !(reservation ω) (t.2,t.1.arc.2)

def availableIndices (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) : List (AssignmentIndex v g) :=
  (polarizedIndices R ω).filter (assignmentAccepts Q allow ω)

def availableTickets (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) : List (Ticket v g) :=
  (availableIndices R Q allow ω).map assignmentTicket

theorem polarizedIndices_nd (R : Graph v) (ω : Address v g→Bool) : (polarizedIndices R ω).Nodup := by
  unfold polarizedIndices
  apply List.pairwise_flatMap.mpr
  have nd : (polarized R ω).Nodup := nodup_key_of_injective_on _ _ R.nodup (fun _ _ h => congrArg Prod.fst h)
  refine ⟨fun i _ => nodup_key_of_injective_on _ _ (List.nodup_finRange g)
    (fun _ _ h => congrArg Prod.snd h),?_⟩
  exact nd.imp (fun {i j} ne x hx y hy eq => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq))

theorem available_tickets_nd (R : Graph v) (Q : List (Request v g))
    (allow : Fin g×Fin v→Bool) (ω : Address v g→Bool) :
    (availableTickets R Q allow ω).Nodup :=
  nodup_key_of_injective_on _ _ ((polarizedIndices_nd R ω).filter _) (fun _ _ h => assignment_ticket_inj h)

theorem polarized_index_mem {R : Graph v} {ω : Address v g→Bool} {t : AssignmentIndex v g} :
    t∈polarizedIndices R ω ↔ t.1.1∈R.edges ∧ ω (.inl t.1.1)=t.1.2 := by
  constructor
  · intro ht
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    unfold polarized at he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    exact ⟨hz,rfl⟩
  · rintro ⟨he,dir⟩
    exact List.mem_flatMap.mpr ⟨t.1,List.mem_map.mpr ⟨t.1.1,he,Prod.ext rfl dir⟩,
      List.mem_map.mpr ⟨t.2,List.mem_finRange _,by cases t; rfl⟩⟩

theorem accepted_membership {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
    {ω : Address v g→Bool} {t : Ticket v g} (ht : t∈availableTickets R Q allow ω) :
    t.request∈Q ∧ t.edge∈sampleArcs R ω ∧ allow t.slot=true ∧ reservation ω t.slot=false := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  have pol := polarized_index_mem.mp (List.mem_filter.mp hs).1
  have b := Bool.and_eq_true_iff.mp (List.mem_filter.mp hs).2
  have g := Bool.and_eq_true_iff.mp b.1
  exact ⟨of_decide_eq_true g.1,(tag_sample_membership R ω s.1 pol.1).mpr pol.2,g.2,
      by change reservation ω (s.2,s.1.arc.2)=false; simpa using b.2⟩

def availableWeight (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat) :
    Fin (availableTickets R Q allow ω).length→Rat :=
  fun i =>
    let t := (availableIndices R Q allow ω)[i.val]'(by simpa only [availableTickets,List.length_map] using i.isLt)
    nativeWeight a d t.1 t.2

end BHPT.TerminalMoments
