module
public import BHPT.PathCOddActualBatch
public import BHPT.PathCaseOddGuestDraw

@[expose] public section

/-! Read Hall's first and second moments on actual host labels and
guest masks. This preserves the exceptional equal-guest role pairs. -/
namespace BHPT.PathCase.OddRow
open BHPT.SmallCore BHPT.Coins BHPT.Nibble

variable {v g : Nat} (J : OddRow g) (H : Graph v) (o : Fin v)
  (raw : Fin g→Fin v→Bool)

def oddNeighbors := (oddEdges H o).map (other o)

theorem oddNeighbors_nd : (oddNeighbors H o).Nodup := by
  unfold oddNeighbors
  apply List.pairwise_map.mpr
  exact (oddEdges_nd H o).imp_of_mem fun a b ne e => ne (other_inj a b e)

theorem oddNeighbors_member (x : Fin v) : x∈oddNeighbors H o ↔ H.Adj o x := by
  constructor
  · rintro h
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,adj⟩ := odd_edge_for_other hm
    exact adj
  · rintro ⟨e,hm,⟨ho,hx⟩|⟨ho,hx⟩⟩
    · have h : e∈oddEdges H o := List.mem_filter.mpr ⟨hm,decide_eq_true (.inl ho)⟩
      exact List.mem_map.mpr ⟨e,h,(ite_eq_left ho).trans hx.symm⟩
    · have h : e∈oddEdges H o := List.mem_filter.mpr ⟨hm,decide_eq_true (.inr ho)⟩
      have notlow : o≠e.low := fun eq => e.low_ne_high (eq.symm.trans ho)
      exact List.mem_map.mpr ⟨e,h,(ite_eq_right notlow).trans hx.symm⟩

theorem single_read (i : J.Role) :
    ParityHall.single (fun e a => J.legal o raw a e) (oddEdges H o) i =
      ((oddNeighbors H o).countP (raw (J.roleGuest i)):Nat) := by
  unfold ParityHall.single ParityHall.incidence oddNeighbors
  rw [List.countP_map]
  have h (e : Edge v) : indicator (decide (J.legal o raw i e)) =
      indicator (raw (J.roleGuest i) (other o e)) := by
    cases h : raw (J.roleGuest i) (other o e) <;> simp [legal,h]
  rw [List.map_congr_left (fun e _ => h e)]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,←List.countP_eq_length_filter]
  rfl

theorem pair_read (i j : J.Role) :
    ParityHall.pair (fun e a => J.legal o raw a e) (oddEdges H o) i j =
      ((oddNeighbors H o).countP (fun x => raw (J.roleGuest i) x && raw (J.roleGuest j) x):Nat) := by
  unfold ParityHall.pair ParityHall.incidence oddNeighbors
  rw [List.countP_map]
  have h (e : Edge v) : indicator (decide (J.legal o raw i e)) *
        indicator (decide (J.legal o raw j e)) =
      indicator (raw (J.roleGuest i) (other o e) && raw (J.roleGuest j) (other o e)) := by
    cases i0 : raw (J.roleGuest i) (other o e) <;>
      cases j0 : raw (J.roleGuest j) (other o e) <;> simp [legal,i0,j0,indicator]
  rw [List.map_congr_left (fun e _ => h e)]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,←List.countP_eq_length_filter]
  rfl

theorem forward_read (i : J.Role) :
    (Hall.neighbors (J.legal o raw) [i] (oddEdges H o)).length =
      (oddNeighbors H o).countP (raw (J.roleGuest i)) := by
  unfold Hall.neighbors oddNeighbors
  rw [List.countP_map,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  cases h : raw (J.roleGuest i) (other o e) <;> simp [legal,h]

theorem count_guests (f : Fin g→Bool) :
    J.roles.countP (fun a => f (J.roleGuest a)) = J.anchored.countP f+2*J.passing.countP f := by
  rw [OddRow.roles,List.countP_append]
  have s (k : Fin J.passing.length) :
      ([.passing (k,false),.passing (k,true)] : List J.Role).countP
        (fun a => f (J.roleGuest a)) =
      2*(if f (J.passing.get k) then 1 else 0) := by
    simp only [List.countP_cons,List.countP_nil,roleGuest]
    omega
  rw [List.countP_flatMap]
  simp only [Function.comp_def]
  rw [List.map_congr_left (fun k _ => s k)]
  have h : ((List.finRange J.passing.length).map fun k =>
      2*(if f (J.passing.get k) then 1 else 0)).sum=
      2*J.passing.countP (fun i => f i) := by
    have gEq : (List.finRange J.passing.length).map J.passing.get=J.passing := by
      simp [List.finRange,List.map_ofFn,Function.comp_def]
    have h (W : List (Fin J.passing.length)) :
        (W.map fun i => 2*(if f (J.passing.get i) then 1 else 0)).sum =
        2*((W.map J.passing.get).countP (fun i => f i)) := by
      induction W with
      | nil => simp
      | cons a L ih => simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]; omega
    exact (h _).trans (congrArg (fun Z => 2*(Z.countP (fun i => f i))) gEq)
  rw [h]
  congr 1
  simp only [List.countP_map,Function.comp_def]
  have eq : (List.finRange J.anchored.length).map J.anchored.get=J.anchored := by
    simp [List.finRange,List.map_ofFn,Function.comp_def]
  simpa only [List.countP_map,Function.comp_def,roleGuest] using congrArg (List.countP f) eq

theorem role_multiplicity (i : Fin g) :
    J.roles.countP (fun a => J.roleGuest a==i)≤2 := by
  rw [J.count_guests (· == i)]
  have a : J.anchored.countP (· == i) ≤ 1 := DHall.column_one J.anchorDistinct i
  have p : J.passing.countP (· == i) ≤ 1 := DHall.column_one J.passDistinct i
  by_cases h : i∈J.anchored
  · have z : J.passing.countP (· == i) = 0 := List.countP_eq_zero.mpr (fun x hx e =>
      J.separate i h ((beq_iff_eq.mp e) ▸ hx))
    omega
  · have z : J.anchored.countP (· == i) = 0 := List.countP_eq_zero.mpr (fun x hx e =>
      h ((beq_iff_eq.mp e) ▸ hx))
    omega

theorem trace_role_multiplicity (X : List J.Role) (nd : X.Nodup) (sub : X⊆J.roles) (i : Fin g) :
    X.countP (fun a => J.roleGuest a==i)≤2 :=
  Nat.le_trans (CPrecharge.Work.countP_sub X J.roles _ nd sub) (J.role_multiplicity i)

theorem reverse_twice_passing (e : Edge v) :
    2*(J.passing.countP (fun i => raw i (other o e)))≤
      (Hall.neighbors (fun e a => J.legal o raw a e) [e] J.roles).length := by
  have g : (Hall.neighbors (fun e a => J.legal o raw a e) [e] J.roles).length =
      J.roles.countP (fun a => raw (J.roleGuest a) (other o e)) := by
    unfold Hall.neighbors
    rw [List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro a _
    cases h : raw (J.roleGuest a) (other o e) <;> simp [legal,h]
  rw [g,J.count_guests (fun j => raw j (other o e))]
  exact Nat.le_add_left _ _

end BHPT.PathCase.OddRow
