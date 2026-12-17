module
public import BHPT.PathChestRich

@[expose] public section

/-! A rectangle may be an entire pair of classes or the link
of a reserved third vertex. Existing link centres are retained
literally when one or more further same-side neighbours are
requested. -/

namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X Y : List (Fin b)}
  {c d : Role} {B : List (Site b)} {u : Rat}

structure Arena (E : ArcStock b) (M : List (Fin b)) (u : Rat)
    (X : List (Fin b)) (c : Role) (B : List (Site b)) : Prop where
  valid : Valid E
  regular : Rich E M X u
  inside : X ⊆ M
  roster : Admissible c B
  centred : B ⊆ sites M

def neighbours (E : ArcStock b) (c d : Role)
    (ys : List (Fin b)) (x : Fin b) :=
  ys.all (fun y => contact E c d x y)

theorem neighbours_eq (E : ArcStock b) (c d : Role) (X ys : List (Fin b))
    (B : List (Site b)) :
    (fieldOf E X c B).filter (neighbours E c d ys) =
      X.filter (canSee E c (ys.map (d,·) ++ B)) := by
  rw [fieldOf,List.filter_filter]
  apply List.filter_congr
  intro x _
  simp [canSee,neighbours,contact,List.all_append,List.all_map,Function.comp_def]

namespace Arena
variable (q : Arena E M u X c B)
include q

theorem card : mass X ≤ u*mass (fieldOf E X c B) := q.regular c B q.roster q.centred

theorem positive (xp : 0 < mass X) (u0 : 0 ≤ u) : 0 < mass (fieldOf E X c B) := by
  apply Rat.lt_of_mul_lt_mul_left _ u0
  rw [Rat.mul_zero]
  have e := q.card;grind

theorem cover (r : Arena E M u Y d B)
    (dif : c ≠ d) {ys : List (Fin b)}
    (sub : ys ⊆ fieldOf E Y d B) (few : ys.length+B.length ≤ 8) :
    mass X ≤ u*capacity (fieldOf E X c B) (neighbours E c d ys) := by
  rw [capacity,neighbours_eq]
  let Z := ys.map (d,·)
  have tags (z : Site b) (hz : z ∈ Z) : z.1 = d := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; rfl
  have distinct (z : Site b) (hz : z ∈ Z) (t) (ht : t ∈ B) : z.2 ≠ t.2 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact distinct_link q.valid (List.all_eq_true.mp (List.mem_filter.mp (sub hy)).2 _ ht)
  apply q.regular.with_repeats c (Z++B)
  · rw [List.length_append,List.length_map];exact few
  · refine List.append_subset.mpr ⟨?_,q.centred⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact at_site.mpr (r.inside (field_sub _ _ (sub hy)))
  · intro z hz
    rcases List.mem_append.mp hz with left|right
    · rw [tags z left];exact dif
    · exact q.roster.2.2 _ right
  · intro z hz t ht eq
    rcases List.mem_append.mp hz with a|a <;> rcases List.mem_append.mp ht with b|b
    · exact Prod.ext ((tags _ a).trans (tags _ b).symm) eq
    · exact False.elim (distinct z a t b eq)
    · exact False.elim (distinct t b z a eq.symm)
    · exact key_injective q.roster.2.1 a b eq

theorem wide (r : Arena E M u Y d B) (dif : c ≠ d)
    (small : B.length ≤ 6) (u0 : 0 ≤ u) :
    Wide (fieldOf E X c B) (fieldOf E Y d B) (contact E c d) (u*u) := by
  apply wide_from_common _ _ _ u u u0 u0
  · intro y hy
    apply Rat.le_trans (field_size _ _ _)
    have s : [y] ⊆ fieldOf E Y d B := by intro z hz;rw [List.mem_singleton.mp hz];exact hy
    have e := q.cover r dif s (by simp;omega)
    have f : neighbours E c d [y] = (fun x => contact E c d x y) := by
      funext x;simp [neighbours]
    rw [f] at e;exact e
  · intro x hx z hz
    apply Rat.le_trans (field_size _ _ _)
    have s : [x,z] ⊆ fieldOf E X c B := by
      intro a ha
      simp at ha
      rcases ha with rfl|rfl <;> assumption
    have e := r.cover q (Ne.symm dif) s (by simp;omega)
    have f : neighbours E d c [x,z] =
        (fun y => contact E c d x y && contact E c d z y) := by
      funext y
      simp only [neighbours,List.all_cons,List.all_nil,Bool.and_true,contact]
      rw [symm_link E (d,y) (c,x),symm_link E (d,y) (c,z)]
    rw [f] at e;exact e

theorem solve (r : Arena E M u Y d B) (dif : c ≠ d)
    (small : B.length ≤ 6) (u0 : 0 ≤ u)
    (xp : 0 < mass X) (yp : 0 < mass Y)
    {rows cols : Fin b → Rat} {e : Rat}
    (z : Demand (fieldOf E X c B) (fieldOf E Y d B) rows cols e) :
    ∃ W, Solution (fieldOf E X c B) (fieldOf E Y d B)
      (contact E c d) rows cols (9*e*(u*u)) W :=
  solve_rectangle (q.positive xp u0) (r.positive yp u0) (Rat.mul_nonneg u0 u0)
    (q.wide r dif small u0) z

end Arena
end BHPT.PathCase.Engine
