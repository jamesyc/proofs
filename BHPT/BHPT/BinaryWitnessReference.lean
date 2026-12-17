module
public import BHPT.BinaryStockStability

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

theorem native_witness_reference (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (ω : Address v g→Bool) (a : EdgeTag v→Fin g→Rat) (d : Rat) (task : Ticket v g) :
    witnessStock (availableTickets R Q allow ω) (sampleArcs R ω) allow (reservation ω)
      (availableWeight R Q allow ω a d) task =
      nativeStock R Q allow ω a d (fun t => supportedTicket allow (reservation ω) task (assignmentTicket t)) := by
  let T := availableIndices R Q allow ω
  let A := (sampleArcs R ω).filter (outgoingMask task.tail)
  let k (t : AssignmentIndex v g) := supportedTicket allow (reservation ω) task (assignmentTicket t)
  let mass (t : AssignmentIndex v g) := nativeWeight a d t.1 t.2*indicator (k t)
  let pay (e : Directed v) (t : AssignmentIndex v g) :=
    if e=t.1.arc then mass t else 0
  have r (e : Directed v) :
      rowStock (initial (ticketHypergraph (availableTickets R Q allow ω))) (arcCode e g)
        (fun f => availableWeight R Q allow ω a d f*
          indicator (supportedTicket allow (reservation ω) task (availableTickets R Q allow ω)[f]))=
        (T.map (pay e)).sum := by
    have h := pullback_ticket_row T assignmentTicket mass (arcCode e g)
    have eq : (fun t => if arcCode e g∈(assignmentTicket t).resources then mass t else 0)=pay e := by
      funext t
      dsimp only [pay]
      by_cases h : e=t.1.arc
      · rw [ite_eq_left h,ite_eq_left ((assignmentTicket t).exact_arc e |>.mpr h)]
      · rw [ite_eq_right h,ite_eq_right (fun p => h (((assignmentTicket t).exact_arc e).mp p))]
    rw [eq] at h
    have E : (fun f : Fin (availableTickets R Q allow ω).length =>
      availableWeight R Q allow ω a d f*
        indicator (supportedTicket allow (reservation ω) task (availableTickets R Q allow ω)[f])) =
      fun f => mass (T[f.val]'(by simpa only [T,availableTickets,List.length_map] using f.isLt)) := by
      funext f
      change _=nativeWeight a d _ _*indicator (k _)
      unfold k
      rw [show (availableTickets R Q allow ω)[f]=assignmentTicket
        (T[f.val]'(by simpa only [T,availableTickets,List.length_map] using f.isLt)) from List.getElem_map assignmentTicket]
      rfl
    rw [E]
    exact h
  unfold witnessStock
  rw [List.map_congr_left (fun e _ => r e),rat_sum_map_swap A T pay]
  have exactRow (t : AssignmentIndex v g) (ht : t∈T) :
      (A.map fun e => pay e t).sum=mass t := by
    by_cases support : k t=true
    · have hs := (supportedTicket_iff _ _ _ _).mp support
      have tag := polarized_index_mem.mp (List.mem_filter.mp ht).1
      have ha : t.1.arc∈A := List.mem_filter.mpr
        ⟨(tag_sample_membership R ω _ tag.1).mpr tag.2,decide_eq_true hs.1⟩
      have nd : A.Nodup := (sample_arcs_nd R ω).filter _
      have p : (A.filter (fun u => decide (u=t.1.arc))).Perm [t.1.arc] :=
        (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr (by
          intro u
          simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
          exact ⟨And.right,fun e => ⟨e.symm ▸ ha,e⟩⟩)
      unfold pay
      have s := sum_filter_as_ite A (fun e => decide (e=t.1.arc)) (fun _ => mass t)
      simp only [decide_eq_true_eq] at s
      rw [←s,rat_sum_perm p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    · have h : k t=false := by cases e : k t <;> simp_all
      have mz : mass t=0 := by simp [mass,h,indicator,Rat.mul_zero]
      rw [mz]
      have E : (fun e => pay e t)=(fun _ => 0) := by funext; simp [pay,mz]
      rw [E,rat_sum_const,Rat.mul_zero]
  rw [List.map_congr_left exactRow]
  unfold nativeStock
  rw [sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  unfold mass
  cases h : k t
  · simp [k] at h
    simp [indicator,Rat.mul_zero,h]
  · simp [k] at h
    simp [indicator,Rat.mul_one,h]

end BHPT.TerminalMoments
