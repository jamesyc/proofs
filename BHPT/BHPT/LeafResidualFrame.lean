module
public import BHPT.LeafResidualCount

@[expose] public section

namespace BHPT.Leaf
open Binary
variable {m v : Nat} {F : Family m}

def paidResidual (P : Frames F v) : Graph v :=
  ⟨(Edge.complete v).filter (fun e => decide (e.val∉oldNames P)),(Edge.graphComplete v).nodup.filter _⟩

theorem paid_residual_exact (P : Frames F v) (e : Edge v) :
    e∈(paidResidual P).edges ↔ e.val∉oldNames P := by
  simp only [paidResidual,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun x => ⟨Edge.mem_complete e,x⟩⟩

def occupied (P : Frames F v) (i : Fin m) : List (Fin v) :=
  ((List.finRange (F i).order).filter (P i).active).map (P i).pin

def unpaidSeats (P : Frames F v) (p : Fin m×Fin v) : Bool :=
  decide (p.2∉occupied P p.1)

theorem free_seats_compatible (P : Frames F v) : Compatible P (unpaidSeats P) := by
  intro i x z active free eq
  exact (of_decide_eq_true free)
    (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_finRange _,active⟩,eq.symm⟩)

/-- The terminal painter may reserve a proper subset of the unused
guest slots. Keeping the mask separate is essential for (I). -/
def reservedSeats (P : Frames F v) (M : Fin m×Fin v→Bool) (p : Fin m×Fin v) : Bool :=
  M p && unpaidSeats P p

theorem reserved_seats_compatible (P : Frames F v) (M : Fin m×Fin v→Bool) :
    Compatible P (reservedSeats P M) :=
  fun i x z active good => free_seats_compatible P i x z active (Bool.and_eq_true_iff.mp good).2

theorem paid_residual_disjoint (P : Frames F v) :
    ∀ e∈oldNames P,e∉(paidResidual P).edges.map Subtype.val := by
  intro e ep h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  exact (paid_residual_exact P a |>.mp m) ep

theorem internal_name_lifts (P : Frames F v) (e : Orientation.Arc v) (m : e∈oldNames P) :
    ∃ a : Edge v,a.val=e := by
  obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
  have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp mo).2
  have ne : (P o.1).pin o.2.low≠(P o.1).pin o.2.high :=
    fun eq => o.2.low_ne_high ((P o.1).pinInj h.1 h.2 eq)
  exact ⟨Edge.ofDistinct _ _ ne,name_ofDistinct ne⟩

theorem paid_residual_partition (P : Frames F v) (D : (oldNames P).Nodup) :
    (paidResidual P).edges.length+(oldNames P).length=(Edge.complete v).length := by
  let U := (Edge.complete v).filter (fun e => decide (e.val∈oldNames P))
  have nd : (U.map Subtype.val).Nodup := List.pairwise_map.mpr
    (((Edge.graphComplete v).nodup.filter _).imp (fun ne h => ne (Subtype.ext h)))
  have pp := (List.perm_ext_iff_of_nodup nd D).mpr (by
    intro x
    constructor
    · intro m
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp he).2
    · intro h
      obtain ⟨e,a⟩ := internal_name_lifts P x h
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨Edge.mem_complete e,decide_eq_true (a.symm ▸ h)⟩,a⟩)
  have b := pp.length_eq
  rw [List.length_map] at b
  have part := (List.filter_append_perm (fun e : Edge v => decide (e.val∈oldNames P)) (Edge.complete v)).length_eq
  rw [List.length_append] at part
  have eq : (fun e : Edge v => !decide (e.val∈oldNames P))=(fun e => decide (e.val∉oldNames P)) := by
    funext e
    by_cases h : e.val∈oldNames P <;> simp [h]
  rw [eq] at part
  change U.length+(paidResidual P).edges.length=(Edge.complete v).length at part
  omega

theorem paid_residual_count {n : Nat} (P : Frames F (hostOrder n)) (Pleaf : LeafEdges P)
    (D : (oldNames P).Nodup) (sat : totalEdges F=hostBudget n) :
    (requests P).length=(paidResidual P).edges.length := by
  have a := before_terminal_budget P Pleaf
  have b := paid_residual_partition P D
  rw [sat] at a
  rw [exactHostBudget] at b
  omega

end BHPT.Leaf
