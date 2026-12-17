module
public import BHPT.BinaryRepair

@[expose] public section

namespace BHPT.Binary

abbrev Request (v g : Nat) := Fin v × Fin g
abbrev Directed (v : Nat) := Fin v × Fin v

theorem load_perm [DecidableEq β] {L R : List α} (h : L.Perm R) (key : α→β) (x : β) :
    load L key x = load R key x :=
  (h.filter _).length_eq

private theorem has_fiber [DecidableEq β] (L : List α) (key : α→β) (x : β)
    (h : 0 < load L key x) : ∃ a∈L, key a=x := by
  have pos : 0 < (L.filter (fun a => decide (key a=x))).length := h
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp pos
  have h' := List.mem_filter.mp ha
  exact ⟨a,h'.1,of_decide_eq_true h'.2⟩

/-- Unused directed edges are paired with original missing requests
exactly, using equality of their counts at every tail. -/
theorem match_by_tail (requests : List (Request v g)) (edges : List (Directed v))
    (balanced : ∀ y, load requests Prod.fst y = load edges Prod.fst y) :
    ∃ tasks : List (Ticket v g),
      tasks.map Ticket.request = requests ∧ (tasks.map Ticket.edge).Perm edges := by
  induction requests generalizing edges with
  | nil =>
    cases edges with
    | nil => exact ⟨[],rfl,List.Perm.nil⟩
    | cons e E =>
      have h := balanced e.1
      simp only [load_cons] at h
      change 0 = 1 + load E Prod.fst e.1 at h
      omega
  | cons r A ih =>
    have hp : 0 < load edges Prod.fst r.1 := by
      rw [← balanced r.1,load_cons,ite_eq_left rfl]
      omega
    obtain ⟨e,he,et⟩ := has_fiber edges Prod.fst r.1 hp
    have perm := List.perm_cons_erase he
    have balance' : ∀ y, load A Prod.fst y = load (edges.erase e) Prod.fst y := by
      intro y
      have a := balanced y
      have h := load_perm perm Prod.fst y
      rw [load_cons] at a h
      rw [et] at h
      omega
    obtain ⟨tasks,req,pe⟩ := ih (edges.erase e) balance'
    let t : Ticket v g := ⟨r.1,r.2,e.2⟩
    have et' : t.edge = e := Prod.ext et.symm rfl
    exact ⟨t::tasks,by simpa [t,Ticket.request] using congrArg (r::·) req,
      by simp only [List.map_cons,et']; exact (pe.cons e).trans perm.symm⟩

/-- Data before pairing the unused edges with tasks. The preceding
orientation and partial matching must provide the per-tail equality. -/
structure Unpaired (v g : Nat) where
  original : List (Ticket v g)
  requests : List (Request v g)
  edges : List (Directed v)
  allowed : Fin g × Fin v → Bool
  reserved : Fin g × Fin v → Bool
  requestDistinct : (original.map Ticket.request ++ requests).Nodup
  edgeDistinct : (original.map Ticket.edge ++ edges).Nodup
  oldSlots : (original.map Ticket.slot).Nodup
  oldAllowed : ∀ t∈original, allowed t.slot = true
  oldUnreserved : ∀ t∈original, reserved t.slot = false
  balanced : ∀ y, load requests Prod.fst y = load edges Prod.fst y

namespace Unpaired

def toInstance (U : Unpaired v g) (T : List (Ticket v g)) (req : T.map Ticket.request = U.requests)
    (edg : (T.map Ticket.edge).Perm U.edges) : Instance v g where
  original := U.original
  tasks := T
  allowed := U.allowed
  reserved := U.reserved
  requests := by rw [List.map_append,req]; exact U.requestDistinct
  edges := by
    rw [List.map_append]
    exact (edg.append_left _).symm.nodup U.edgeDistinct
  originalSlots := U.oldSlots
  originalAllowed := U.oldAllowed
  originalUnreserved := U.oldUnreserved

noncomputable def availableWitnesses (U : Unpaired v g) (t : Ticket v g) : List (Ticket v g) :=
  switchWitnesses U.original U.allowed U.reserved t

structure Result (U : Unpaired v g) where
  assignments : List (Ticket v g)
  exactRequests : (assignments.map Ticket.request).Perm (U.original.map Ticket.request ++ U.requests)
  exactEdges : (assignments.map Ticket.edge).Perm (U.original.map Ticket.edge ++ U.edges)
  uniqueSlots : (assignments.map Ticket.slot).Nodup
  legal : ∀ t∈assignments, U.allowed t.slot = true

/-- Directing a simple physical graph forbids both loops and the simultaneous
use of the two directions of one physical edge. The ledger preserves this
input condition, as well as exact oriented edge coverage. -/
def simpleOrientation (E : List (Directed v)) : Prop :=
  ∀ e∈E, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E

theorem Result.preserves_simple_orientation {U : Unpaired v g} (C : U.Result)
    (h : simpleOrientation (U.original.map Ticket.edge ++ U.edges)) :
    simpleOrientation (C.assignments.map Ticket.edge) := by
  intro e he
  have he' := h e (C.exactEdges.subset he)
  exact ⟨he'.1,fun bad => he'.2 (C.exactEdges.subset bad)⟩

/-- Integer reserve ledger for the paper's deterministic finish, with
all possible unmatched-request/unused-edge pairs treated at their own
tail. The quota is 3H + 2F + twice the saturation cardinality. -/
theorem repair (U : Unpaired v g) (H F : Nat) (positiveF : 0 < F)
    (tails : ∀ y, load U.requests Prod.fst y ≤ H)
    (guests : ∀ i, load U.requests Prod.snd i ≤ H)
    (tips : ∀ x, load U.edges Prod.snd x ≤ H)
    (supply : ∀ t : Ticket v g, t.request∈U.requests → t.edge∈U.edges →
      3*H+2*F+2*(2*U.requests.length/F) < (U.availableWitnesses t).length) :
    Nonempty U.Result := by
  obtain ⟨T,req,edg⟩ := match_by_tail U.requests U.edges U.balanced
  let I := U.toInstance T req edg
  have len : T.length = U.requests.length := by
    simpa only [List.length_map] using congrArg List.length req
  have loadTail (y : Fin v) : load T Ticket.tail y = load (T.map Ticket.request) Prod.fst y := by
    simp only [load,count,List.filter_map,List.length_map,Function.comp_def,Ticket.request]
    apply congrArg List.length
    apply List.filter_congr
    intro _ _
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h),fun h => decide_eq_true (of_decide_eq_true h)⟩
  have loadGuest (i : Fin g) : load T Ticket.guest i = load (T.map Ticket.request) Prod.snd i := by
    simp only [load,count,List.filter_map,List.length_map,Function.comp_def,Ticket.request]
    apply congrArg List.length
    apply List.filter_congr
    intro _ _
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h),fun h => decide_eq_true (of_decide_eq_true h)⟩
  have loadTip (x : Fin v) : load T Ticket.tip x = load (T.map Ticket.edge) Prod.snd x := by
    simp only [load,count,List.filter_map,List.length_map,Function.comp_def,Ticket.edge]
    apply congrArg List.length
    apply List.filter_congr
    intro _ _
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h),fun h => decide_eq_true (of_decide_eq_true h)⟩
  let B : Budget I := {
    forced := H
    flexible := F
    saturated := 2*U.requests.length/F
    tailLoad := fun y => (loadTail y).symm ▸ req.symm ▸ tails y
    guestLoad := fun i => (loadGuest i).symm ▸ req.symm ▸ guests i
    tipLoad := fun x => (loadTip x).symm ▸ (load_perm edg Prod.snd x).symm ▸ tips x
    saturation := by
      change 2*T.length < F*(2*U.requests.length/F+1)
      rw [len,Nat.mul_add,Nat.mul_one]
      have hd := Nat.mod_add_div (2*U.requests.length) F
      have hr := Nat.mod_lt (2*U.requests.length) positiveF
      omega
    many := by
      intro t ht
      have hr : t.request∈T.map Ticket.request := List.mem_map.mpr ⟨t,ht,rfl⟩
      have he : t.edge∈T.map Ticket.edge := List.mem_map.mpr ⟨t,ht,rfl⟩
      rw [req] at hr
      exact supply t hr (edg.subset he)
  }
  obtain ⟨C⟩ := binary_repair B
  refine ⟨⟨C.assignments,?_,?_,C.slots,C.allowed⟩⟩
  · have h := C.requests
    change (C.assignments.map Ticket.request).Perm ((U.original++T).map Ticket.request) at h
    simpa only [List.map_append,req] using h
  · have h := C.edges
    change (C.assignments.map Ticket.edge).Perm ((U.original++T).map Ticket.edge) at h
    rw [List.map_append] at h
    exact h.trans (edg.append_left _)

end Unpaired
end BHPT.Binary
