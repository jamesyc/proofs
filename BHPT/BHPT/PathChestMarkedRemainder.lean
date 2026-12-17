module
public import BHPT.PathChestGuestMarks

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

/-- All unseen triangles, including the entire list produced by
recursive descent, are paid at once by the *same* unmarked read. -/
theorem visible_interval (C : Chest b j) (O : List (Fin b)) (g : Option (Fin j))
    (c : Role) (x : Fin b) (D H : List (Trio b)) :
    visible C O g c x D ≤ marked C g c x (D++H) ∧
    marked C g c x (D++H) + visible C O none c x D ≤
      visible C O g c x D + (D++H).countP (fun d => Round.corner d c == x) := by
  induction D with
  | nil =>
    have m : H.countP (rootFlag c x (coloursOpen C g c)) ≤
        H.countP (fun d => Round.corner d c == x) := by
      apply List.countP_mono_left
      intro d _ h
      exact (Bool.and_eq_true _ _ |>.mp h).1
    simpa [visible,marked] using m
  | cons d D ih =>
    simp only [visible,marked,List.cons_append,List.countP_cons] at *
    have t : coloursOpen C none c d = true := rfl
    simp only [rootFlag,scanOpen,t,Bool.and_true] at *
    grind

def referenceCells (C : Chest b j) (O : List (Fin b)) (g : Option (Fin j))
    (c : Role) (x : Fin b) (B : Book b) :=
  total (List.finRange b) (fun y => total B.M (fun z =>
    B.pay (rotate c x y z) *
      indicator (decide (y ∈ O ∧ z ∈ O) && (flag C g c.next y && flag C g c.prev z))))

theorem predict_visible (B : Book b) :
    predicted B (ray C O g c x) = referenceCells C O g c x B := by
  simp only [ray,predicted_row,referenceCells,tag_rotated]

theorem marked_task (C : Chest b j) (L : List (Triangle b)) (s : Fin j) (z : Fin b) :
    marked C (some s) .z z (L.map Cascade.triple) = (C.eligible L (s,z)).length := by
  rw [marked,List.countP_map,Chest.eligibility_eq,fibre,List.countP_eq_length_filter,
    List.countP_eq_length_filter,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  exact Bool.and_comm _ _

def side : Bool → Role
  | false => .x
  | true => .y

theorem marked_side (C : Chest b j) (L : List (Triangle b)) (s : Fin j) (x : Fin b)
    (w : Bool) :
    L.countP (C.projection w s x) ≤ marked C (some s) (side w) x (L.map Cascade.triple) := by
  rw [marked,List.countP_map]
  apply List.countP_mono_left
  intro t _ a
  cases w <;> simp [Chest.projection,Chest.activeLink,Chest.openSlot,Chest.through,Triangle.endAt,
    side,rootFlag,coloursOpen,flag,mark,guestWord,Literal.atIndex,Role.next,Role.prev,
    Round.corner,Cascade.triple] at a ⊢ <;> grind

end BHPT.PathCase.Engine.Measure
