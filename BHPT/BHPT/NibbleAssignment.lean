module
public import BHPT.NibbleFrozen

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def State.valueAt (S : State G) (f : Factor v m) : Rat :=
  ((S.matching.find? fun e => decide (f.site∈G.support e)).map f.value).getD f.base

def Factor.freeze (S : State G) (f : Factor v m) : Factor v m :=
  if S.active f.site then f else {f with base := S.valueAt f, ref := S.valueAt f}

theorem Factor.freeze_site (S : State G) (f : Factor v m) : (f.freeze S).site=f.site := by
  unfold freeze
  split <;> rfl

theorem Factor.freeze_active (S : State G) (f : Factor v m) (h : S.active f.site=true) :
    f.freeze S=f := ite_eq_left h

theorem Factor.freeze_frozen (S : State G) (f : Factor v m) : (f.freeze S).frozen S := by
  intro h
  have q : S.active f.site=false := by simpa only [freeze_site] using h
  simp [freeze,q]

theorem Factor.value_box (S : State G) (f : Factor v m) (C : Rat) (h : f.Boxed C) :
    Box (S.valueAt f) C := by
  unfold State.valueAt
  cases a : S.matching.find? (fun e => decide (f.site∈G.support e)) with
  | none => exact h.1
  | some e => exact h.2.2 e

theorem Factor.freeze_box (S : State G) (f : Factor v m) (C : Rat) (h : f.Boxed C) :
    (f.freeze S).Boxed C := by
  unfold freeze
  split
  · exact h
  · exact ⟨f.value_box S C h,f.value_box S C h,h.2.2⟩

theorem retired_no_selection (S : State G) (f : Factor v m) (ω : Address v m→Bool)
    (inactive : S.active f.site=false) :
    ((selected S (fun e => ω (.inl e))).find? fun e => decide (f.site∈G.support e))=none := by
  apply List.find?_eq_none.mpr
  intro e he contra
  have a := proposed_active (selected_proposed he) (of_decide_eq_true contra)
  rw [inactive] at a
  contradiction

theorem active_no_previous (S : State G) (f : Factor v m) (active : S.active f.site=true) :
    (S.matching.find? fun e => decide (f.site∈G.support e))=none := by
  apply List.find?_eq_none.mpr
  intro e he contra
  have a := S.unused e he f.site (of_decide_eq_true contra)
  rw [active] at a
  contradiction

theorem new_assignment_value (S : State G) (f : Factor v m) (ω : Address v m→Bool) :
    f.base+jumpSum S f.site f.value f.base ω =
      (((selected S (fun e => ω (.inl e))).find? fun e => decide (f.site∈G.support e)).map f.value).getD f.base := by
  rw [jump_selected]
  have eq : (acceptedAt S f.site ω).head? =
      ((selected S (fun e => ω (.inl e))).find? fun e => decide (f.site∈G.support e)) := List.head?_filter
  rw [←eq]
  have cap := at_most_one_accepted S f.site ω
  cases q : acceptedAt S f.site ω with
  | nil => simp [Rat.add_zero]
  | cons e A =>
    have empty : A=[] := List.length_eq_zero_iff.mp (by rw [q,List.length_cons] at cap; omega)
    subst A
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.head?_cons,Option.map_some,Option.getD_some]
    grind

/-- The temporary mixed score reads the *same observable* as the next
state's reference. Prior matching assignments and the uncovered value
are frozen exactly; no separate abstract-match/graph-match handoff. -/
theorem freeze_read_step (S : State G) (f : Factor v m) (ω : Address v m→Bool) :
    (f.freeze S).read S ω =
      (f.freeze (step S (fun e => ω (.inl e)) (fun x => ω (.inr x)))).ref := by
  let S' := step S (fun e => ω (.inl e)) (fun x => ω (.inr x))
  change (f.freeze S).read S ω = (f.freeze S').ref
  have aeq : S'.active f.site=liveAfter S f.site ω := rfl
  cases a : S.active f.site
  · have off : S'.active f.site=false := by simp [S',step,remaining,a]
    have value : S'.valueAt f=S.valueAt f := by
      simp [State.valueAt,S',step,List.find?_append,retired_no_selection S f ω a]
    have old := (f.freeze S).read_inactive S (f.freeze_frozen S)
      (by simpa only [Factor.freeze_site] using a) ω
    rw [old]
    simp [Factor.freeze,a,off,value]
  · rw [f.freeze_active S a]
    by_cases live : liveAfter S f.site ω=true
    · have h : S'.active f.site=true := aeq.trans live
      simp [Factor.freeze,h,Factor.read,potential,live]
    · have off : S'.active f.site=false := by rw [aeq]; cases q : liveAfter S f.site ω <;> simp_all
      rw [show (f.freeze S').ref=S'.valueAt f by simp [Factor.freeze,off]]
      unfold Factor.read potential
      rw [ite_eq_right live,new_assignment_value S f ω]
      simp [State.valueAt,S',step,List.find?_append,active_no_previous S f a]

def referenceTest (T : ProductTest v m) : Rat := (T.map referenceProduct).sum

def freezeTest (S : State G) (T : ProductTest v m) : ProductTest v m :=
  T.map (fun t => t.map (Factor.freeze S))

theorem read_test_next (S : State G) (T : ProductTest v m) (ω : Address v m→Bool) :
    testScore S (freezeTest S T) ω =
      referenceTest (freezeTest (step S (fun e => ω (.inl e)) (fun x => ω (.inr x))) T) := by
  unfold testScore referenceTest freezeTest
  rw [List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  unfold termScore referenceProduct
  simp only [Function.comp_def,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro f _
  exact freeze_read_step S f ω

theorem initial_test_reference (G : Hypergraph v m) (T : ProductTest v m) :
    referenceTest (freezeTest (initial G) T)=referenceTest T := by
  have eq : Factor.freeze (initial G) = (id : Factor v m→Factor v m) := funext (fun _ => rfl)
  simp [freezeTest,eq]

end BHPT.Nibble
