module
public import BHPT.BinarySelection

@[expose] public section

namespace BHPT.Binary

variable {I : Instance v g} {B : Budget I} {R : List (Switch v g)}

noncomputable def untouched (I : Instance v g) (R : List (Switch v g)) : List (Ticket v g) := by
  classical
  exact I.original.filter (fun t => decide (t∉R.map Switch.witness))

@[simp] theorem mem_untouched {t : Ticket v g} :
    t∈untouched I R ↔ t∈I.original ∧ t∉R.map Switch.witness := by
  simp [untouched]

noncomputable def repaired (I : Instance v g) (R : List (Switch v g)) :=
  untouched I R ++ R.flatMap Switch.output

theorem retired_mem (ok : Good B R) {w : Ticket v g} (h : w∈R.map Switch.witness) :
    w∈I.original := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact (I.mem_witnesses.mp (ok.supported s hs)).1

theorem untouched_perm (ok : Good B R) :
    (untouched I R ++ R.map Switch.witness).Perm I.original := by
  classical
  have hD : (untouched I R ++ R.map Switch.witness).Nodup := by
    rw [List.nodup_append]
    exact ⟨I.original_nodup.filter _, ok.retired, fun _ h _ _ eq =>
      (mem_untouched.mp h).2 (eq.symm ▸ ‹_ ∈ R.map Switch.witness›)⟩
  refine (List.perm_ext_iff_of_nodup hD I.original_nodup).mpr ?_
  intro a
  simp only [List.mem_append,mem_untouched]
  refine ⟨fun h => h.elim And.left (retired_mem ok),fun hin => ?_⟩
  by_cases h : a∈R.map Switch.witness
  · exact .inr h
  · exact .inl ⟨hin,h⟩

private theorem output_keys {α : Type} (R : List (Switch v g))
    (key : Ticket v g → α)
    (h : ∀ s∈R, (s.output.map key).Perm [key s.task,key s.witness]) :
    ((R.flatMap Switch.output).map key).Perm ((R.map Switch.task).map key ++ (R.map Switch.witness).map key) := by
  induction R with
  | nil => exact List.Perm.nil
  | cons s R ih =>
    have p := (h s (List.mem_cons_self ..)).append
      (ih (fun t ht => h t (List.mem_cons_of_mem s ht)))
    have move := List.Perm.append_right ((R.map Switch.witness).map key)
      (List.perm_append_singleton (key s.witness) ((R.map Switch.task).map key)).symm
    have step := move.cons (key s.task)
    simp only [List.flatMap_cons,List.map_append,List.map_cons]
    exact p.trans (by simpa [List.append_assoc] using step)

theorem repaired_keys {α : Type} (ok : Good B R) (all : R.map Switch.task = I.tasks)
    (key : Ticket v g → α)
    (h : ∀ s∈R, (s.output.map key).Perm [key s.task,key s.witness]) :
    ((repaired I R).map key).Perm ((I.original ++ I.tasks).map key) := by
  have h₁ := (output_keys R key h).append_left ((untouched I R).map key)
  have h₂ : (((R.map Switch.task).map key) ++ ((R.map Switch.witness).map key)).Perm
       (((R.map Switch.witness).map key) ++ ((R.map Switch.task).map key)) :=
    List.perm_append_comm
  have h₂' := h₂.append_left ((untouched I R).map key)
  have h₃ := ((untouched_perm ok).map key).append_right (I.tasks.map key)
  rw [all] at h₁ h₂'
  simp only [repaired,List.map_append]
  exact h₁.trans (h₂'.trans (by simpa only [List.map_append,List.append_assoc] using h₃))

@[simp] theorem output_slots (R : List (Switch v g)) :
    ((R.flatMap Switch.output).map Ticket.slot) = slots R := by
  rw [List.map_flatMap]
  rfl

theorem slot_properties (ok : Good B R) {z : Fin g × Fin v} (hz : z ∈ slots R) :
    I.allowed z = true ∧ I.reserved z = true := by
  have hs := List.mem_flatMap.mp hz
  obtain ⟨s,hin,hz⟩ := hs
  have h := I.mem_witnesses.mp (ok.supported s hin) |>.2
  simp only [Switch.slots,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨h.2.2.2.1,h.2.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩

/-- All original and formerly missing requests and oriented physical
edges are paid exactly once, with no repeated guest-tip slot. -/
structure Completion (I : Instance v g) where
  assignments : List (Ticket v g)
  requests : (assignments.map Ticket.request).Perm ((I.original++I.tasks).map Ticket.request)
  edges : (assignments.map Ticket.edge).Perm ((I.original++I.tasks).map Ticket.edge)
  slots : (assignments.map Ticket.slot).Nodup
  allowed : ∀ t∈assignments, I.allowed t.slot = true

theorem Completion.unique_requests (C : Completion I) : (C.assignments.map Ticket.request).Nodup :=
  C.requests.symm.nodup I.requests

theorem Completion.unique_edges (C : Completion I) : (C.assignments.map Ticket.edge).Nodup :=
  C.edges.symm.nodup I.edges

noncomputable def complete_plan (ok : Good B R) (all : R.map Switch.task = I.tasks) :
    Completion I where
  assignments := repaired I R
  requests := repaired_keys ok all Ticket.request (by intro s _; exact List.Perm.refl _)
  edges := repaired_keys ok all Ticket.edge (by
    intro s hs
    have ha := (I.mem_witnesses.mp (ok.supported s hs)).2.1
    have h₁ : s.first.edge = s.witness.edge := Prod.ext ha.symm rfl
    have h₂ : s.second.edge = s.task.edge := Prod.ext ha rfl
    simp only [Switch.output,List.map_cons,List.map_nil,h₁,h₂]
    exact List.Perm.swap ..)
  slots := by
    simp only [repaired,List.map_append,output_slots,List.nodup_append]
    have hsub : List.Sublist (untouched I R) I.original := List.filter_sublist
    have hd : ((untouched I R).map Ticket.slot).Nodup :=
      (hsub.map Ticket.slot).nodup I.originalSlots
    refine ⟨hd,ok.distinctSlots,?_⟩
    intro z hz w hw eq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have h₁ := I.originalUnreserved t (mem_untouched.mp ht).1
    have h₂ := (slot_properties ok hw).2
    rw [←eq,h₁] at h₂
    cases h₂
  allowed := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact I.originalAllowed _ (mem_untouched.mp h).1
    · have h' : t.slot∈slots R := by
        rw [← output_slots]
        exact List.mem_map.mpr ⟨t,h,rfl⟩
      exact (slot_properties ok h').1

/-- Deterministic binary switch theorem. The witnesses are relative to the
actual original assignment and the exact demand ledger, not just an
average density or a large number of individually legal slots. -/
theorem binary_repair {I : Instance v g} (B : Budget I) : Nonempty (Completion I) := by
  obtain ⟨R,ok,h⟩ := plan_all B
  exact ⟨complete_plan ok h⟩

end BHPT.Binary
