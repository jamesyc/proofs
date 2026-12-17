module
public import BHPT.PathChestDeviation

@[expose] public section

/-! Relating the three equivalent views of an actual triangle.
An available face has an arc out of the root and two simultaneous
links. A missing edge contributes exactly zero in every view. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X : List (Fin b)} {p d : Rat}

theorem boundary_eq (E : ArcStock b) (c : Role) (x y z : Fin b) :
    boundary E c x y z =
      (contact E c c.next x y && (contact E c.next c.prev y z && contact E c.prev c z x)) := by
  simp only [boundary,through,contact,symm_link E (c.next,y) (c,x)]
  rw [Bool.and_comm (linked E (c.prev,z) (c,x))]

theorem boundary_turn (E : ArcStock b) (c : Role) (x y z : Fin b) :
    boundary E c.next y z x = boundary E c x y z := by
  rw [boundary_eq,boundary_eq,c.next_prev]
  unfold Role.prev
  grind

theorem boundary_off {c : Role} {x y : Fin b}
    (off : contact E c c.next x y ≠ true) (z : Fin b) :
    boundary E c x y z ≠ true := by
  simp [boundary_eq,off]

def possible (E : ArcStock b) (c : Role) (x y : Fin b) :=
  canSee E c.prev [(c,x),(c.next,y)]

theorem boundary_on {c : Role} {x y : Fin b}
    (on : contact E c c.next x y = true) (z : Fin b) :
    boundary E c x y z = possible E c x y z := by
  rw [boundary_eq,on]
  simp only [possible,canSee,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,
    contact,symm_link E (c.next,y) (c.prev,z)]
  rw [Bool.and_comm]

def cardThird (E : ArcStock b) (X : List (Fin b)) (c : Role) (x y : Fin b) :=
  mass (X.filter (possible E c x y))

theorem third_accuracy (v : Valid E) (q : Regular E M X p d)
    {x y : Fin b} (hx : x ∈ M) (hy : y ∈ M)
    {c : Role} (on : contact E c c.next x y = true) :
    Small (d*mass X) (cardThird E X c x y - p*p*mass X) := by
  have ne : x ≠ y := distinct_link v on
  have adm : Admissible c.prev [(c,x),(c.next,y)] := by
    refine ⟨by simp,by simp [ne],?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact c.no_reverse
    · exact c.next.neq
  have a := q _ _ adm (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact at_site.mpr hx
    · exact at_site.mpr hy)
  have eq : p^([(c,x),(c.next,y)] : List (Site b)).length = p*p := by
    change p^((0+1)+1) = p*p
    rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  rw [eq,hits,List.countP_eq_length_filter] at a
  rcases a with ⟨a₁,a₂⟩
  unfold cardThird possible mass
  constructor <;> grind

def sheet (E : ArcStock b) (t : Rat) : Pages b :=
  fun c x y z => if boundary E c x y z then t else 0

theorem sheet_turn (E : ArcStock b) (t : Rat) (c : Role) (x y z : Fin b) :
    sheet E t c.next y z x = sheet E t c x y z := by
  simp only [sheet,boundary_turn E c x y z]

theorem sheet_spin (E : ArcStock b) (t : Rat) (c : Role) (x y z : Fin b) :
    spin (sheet E t .x) c x y z = sheet E t c x y z := by
  cases c
  · rfl
  · exact (sheet_turn E t .x z x y).symm
  · exact sheet_turn E t .z x y z

theorem sheet_zero {c : Role} {x y : Fin b}
    (off : contact E c c.next x y ≠ true) (t : Rat) (z : Fin b) :
    sheet E t c x y z = 0 := by rw [sheet,ite_eq_right (boundary_off off z)]

theorem sheet_sum {c : Role} {x y : Fin b}
    (on : contact E c c.next x y = true) (t : Rat) (X : List (Fin b)) :
    total X (sheet E t c x y) = cardThird E X c x y * t := by
  have h := total_filter X (possible E c x y) (fun _ => t)
  rw [constant] at h
  refine Eq.trans ?_ h.symm
  apply total_eq;intro z _;rw [sheet,boundary_on on]

end BHPT.PathCase.Engine
