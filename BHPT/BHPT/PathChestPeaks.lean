module
public import BHPT.PathChestCone

@[expose] public section

/-! The required overlaps reduce to words of length at most four
in a single layer of the physical tower. Within-role equality is
handled by pruning repeated words; cross-role equality is excluded
by the actual side-edge support of each square. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X : List (Fin b)} {u : Rat} {c d f : Role}

theorem across (E : ArcStock b) (c d : Role) (x y : Fin b) :
    contact E c d x y = contact E d c y x := symm_link E (c,x) (d,y)

theorem field_joint (v : Valid E) (q : Rich E M X u) (ins : X ⊆ M)
    (xp : 0 < mass X) (u0 : 0 ≤ u) (dif : c ≠ d) :
    Joint X X (contact E c d) u := by
  have r := empty_arena v q ins c
  have s := empty_arena v q ins d
  refine ⟨xp,xp,?_,?_⟩
  · intro x hx
    apply rich_blend xp u0
    have one : [x] ⊆ fieldOf E X c [] := by
      rw [full_field];intro t ht;rw [List.mem_singleton.mp ht];exact hx
    have h := s.cover r (Ne.symm dif) one (by simp)
    rw [full_field] at h
    have eq : neighbours E d c [x] = contact E c d x := by
      funext y; simp [neighbours,across E d c]
    rw [eq] at h; exact h
  · intro y hy a ha z hz
    apply rich_blend xp u0
    have sub : [y,a,z] ⊆ fieldOf E X d [] := by
      rw [full_field];intro x h
      simp at h
      rcases h with rfl|rfl|rfl <;> assumption
    have h := r.cover s dif sub (by simp)
    have eq : neighbours E c d [y,a,z] = triple (contact E c d) y a z := by
      funext x; simp [neighbours,triple,Bool.and_assoc]
    rw [full_field,eq] at h;exact h

theorem field_peaks (v : Valid E) (q : Rich E M X u) (ins : X ⊆ M)
    (xp : 0 < mass X) (u0 : 0 ≤ u) (dc : f ≠ c) (dd : f ≠ d) :
    Peaks X X X (contact E c d) (contact E c f) (contact E d f) u := by
  constructor
  intro x hx y hy a ha t ht s
  let T : List (Site b) := [(c,x),(c,a),(d,y),(d,t)]
  have sub : T ⊆ sites M := by
    intro z hz
    rw [at_site]
    simp [T] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> apply ins <;> assumption
  have roles : ∀ z ∈ T, f ≠ z.1 := by
    intro z hz
    simp [T] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have hxy : x ≠ y := distinct_link v s.xy
  have hxt : x ≠ t := distinct_link v s.xb
  have hay : a ≠ y := distinct_link v s.ay
  have hat : a ≠ t := distinct_link v s.ab
  have labels : ∀ w ∈ T, ∀ z ∈ T, w.2 = z.2 → w = z := by
    intro w hw z hz
    simp only [T,List.mem_cons,List.not_mem_nil,or_false] at hw hz
    rcases hw with rfl|rfl|rfl|rfl <;>
      rcases hz with rfl|rfl|rfl|rfl <;> simp <;> grind
  have h := q.with_repeats f T (by simp [T]) sub roles labels
  have eq : canSee E f T = summit (contact E c f) (contact E d f) x y a t := by
    funext z
    simp only [T,canSee,List.all_cons,List.all_nil,Bool.and_true,summit,
      contact,Bool.and_assoc,symm_link E (c,x),symm_link E (c,a),
      symm_link E (d,y),symm_link E (d,t)]
  rw [eq] at h
  exact rich_blend xp u0 h

theorem field_cone (v : Valid E) (q : Rich E M X u) (ins : X ⊆ M)
    (xp : 0 < mass X) (u0 : 0 ≤ u) (dif : c ≠ d) (dc : f ≠ c) (dd : f ≠ d)
    {R : Fin b → Fin b → Rat} {e : Rat} (r : Kernel X X (contact E c d) e R) :
    ∃ J, Cone X X X (contact E c d) (contact E c f) (contact E d f)
      R (coneRate e u) J :=
  cone_solution u0 (field_joint v q ins xp u0 dif) (field_peaks v q ins xp u0 dc dd) r

end BHPT.PathCase.Engine
