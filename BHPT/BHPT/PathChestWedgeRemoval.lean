module
public import BHPT.PathChestWeightError

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

/-! Deleting the absorber changes a cell only if one of its
two movable labels belongs to the absorber. This remains true
when the fixed vertex is itself in the absorber. -/

variable {Z : ArcStock b}
theorem same_link (removed : (Z++R).Perm E) (h : x ∉ labels Z) (c d : Role)
    (y : Fin b) : contact R c d x y = contact E c d x y := by
  have f : ((c,x),(d,y)) ∉ Z := fun h' => h (has_labels h').1
  have r : ((d,y),(c,x)) ∉ Z := fun h' => h (has_labels h').2
  unfold contact linked
  simp [←removed.mem_iff,f,r]

theorem same_window (removed : (Z++R).Perm E) (l : y ∉ labels Z) (r : z ∉ labels Z)
    (c : Role) (x : Fin b) : cells R C g c x y z = cells E C g c x y z := by
  simp only [cells,boundary_eq,same_link removed l,same_link removed r]
  have eq : contact R c c.next x y = contact E c c.next x y := by
    unfold contact
    rw [symm_link R,symm_link E]
    exact same_link removed l _ _ _
  rw [eq]

def charge (M : List (Fin b)) (x : Fin b) := indicator (decide (x ∈ M))

theorem charge_nonneg (M : List (Fin b)) (x : Fin b) :
    0 ≤ charge M x := by unfold charge indicator;split <;> decide

theorem charge_bound (M : List (Fin b)) :
    total (List.finRange b) (charge M) ≤ mass M := by
  have nd := (List.nodup_finRange b).filter (fun z => decide (z ∈ M))
  have n := List.Nodup.length_le_of_subset nd (l₂:=M) (by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  unfold charge
  rw [show total (List.finRange b) (fun x => indicator (decide (x ∈ M))) =
      ((List.finRange b).countP (fun x => decide (x ∈ M)):Rat) from sum_events _ _,
    List.countP_eq_length_filter]
  exact Rat.natCast_le_natCast.mpr n

theorem full_outside (part : (I++O).Perm (List.finRange b))
    (h : y ∉ I++labels Z) : y ∈ O ∧ y ∉ labels Z := by
  have m : y ∈ I++O := part.mem_iff.mpr (by simp)
  simp only [List.mem_append] at m h
  grind

def reduced (R : ArcStock b) (O : List (Fin b)) (C : Chest b j)
    (g : Option (Fin j)) (c : Role) (x y z : Fin b) :=
  decide (y ∈ O ∧ z ∈ O) && cells R C g c x y z

theorem erased (part : (I++O).Perm (List.finRange b)) (removed : (Z++R).Perm E)
    (g : Option (Fin j)) (c : Role) (x y z : Fin b) :
    Small (charge (I++labels Z) y + charge (I++labels Z) z)
      (indicator (reduced R O C g c x y z) - indicator (cells E C g c x y z)) := by
  by_cases q : y ∉ I++labels Z ∧ z ∉ I++labels Z
  · obtain ⟨u,l⟩ := full_outside part q.1
    obtain ⟨v,r⟩ := full_outside part q.2
    have eq : reduced R O C g c x y z = cells E C g c x y z := by
      simp [reduced,u,v,same_window removed l r]
    rw [eq,Rat.sub_self]
    exact Small.zero (Rat.add_nonneg (charge_nonneg ..) (charge_nonneg ..))
  have high : 1 ≤ charge (I++labels Z) y + charge (I++labels Z) z := by
    unfold charge indicator; grind
  apply Small.absorb _ high
  unfold indicator;constructor <;> grind


end BHPT.PathCase.Engine.Measure
