module
public import BHPT.PathChestLift

@[expose] public section

/-! Three outer sides and six crossing rectangles. Crossing
matrices are indexed by their inner endpoint, in BOTH directions.
Each root star is solved only on the two actual link classes. -/
namespace BHPT.PathCase.Engine
open Linear

abbrev Sheets (b : Nat) := Role → Matrix b
abbrev Pages (b : Nat) := Role → Volume b

variable {b : Nat} {E : ArcStock b} {I O M : List (Fin b)}
  {H F B : Sheets b} {U : Pages b} {u e : Rat}

structure Conserved (I O : List (Fin b)) (H F B : Sheets b) : Prop where
  inner : ∀ c z, z ∈ I → total O (F c z) = total O (B c z)
  outer : ∀ (c : Role) x, x ∈ O →
    total O (H c x) + total I (fun z => B c.next z x) =
      total O (fun y => H c.prev y x) + total I (fun z => F c.prev z x)

structure Routed (E : ArcStock b) (I O : List (Fin b)) (H F B : Sheets b)
    (e : Rat) : Prop where
  balance : Conserved I O H F B
  middle : ∀ c, EdgeError E O c e (H c)
  forward : ∀ c z, z ∈ I → ∀ x ∈ O, Small e (F c z x)
  backward : ∀ c z, z ∈ I → ∀ y ∈ O, Small e (B c z y)
  go : ∀ (c : Role) z, z ∈ I → ∀ x ∈ O,
    contact E c.next c x z ≠ true → F c z x = 0
  back : ∀ (c : Role) z, z ∈ I → ∀ y ∈ O,
    contact E c.prev c y z ≠ true → B c z y = 0

def boundary (E : ArcStock b) (c : Role) (z : Fin b) :=
  through E (c,z) c.next c.prev

structure Leaves (E : ArcStock b) (I O : List (Fin b))
    (F B : Sheets b) (e : Rat) (U : Pages b) : Prop where
  entry : ∀ (c : Role) z, z ∈ I →
    Solution O O (boundary E c z) (F c z) (B c z) (e / mass O) (U c z)

theorem Routed.root (s : Routed E I O H F B e) (v : Valid E) (q : Rich E M O u)
    (i : I ⊆ M) (o : O ⊆ M) (op : 0 < mass O) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (c : Role) (z : Fin b) (hz : z ∈ I) :
    ∃ W, Solution O O (boundary E c z) (F c z) (B c z)
      (starRate e u / mass O) W := by
  have d : Demand O O (F c z) (B c z) (e/mass O) := by
    refine ⟨s.balance.inner c z hz,?_,?_⟩
    · rw [anchored O op];exact s.forward c z hz
    · rw [anchored O op];exact s.backward c z hz
  have nz : 0 ≤ e / mass O := by
    rw [Rat.div_def];exact Rat.mul_nonneg e0 (Rat.le_of_lt (Rat.inv_pos.mpr op))
  have fee : 9*(u*(e/mass O))*(u*u) = starRate e u / mass O := by
    unfold starRate; simp only [Rat.div_def];grind
  rw [←fee]
  exact triangle_route (c:=c.next) (d:=c.prev) v q o op (c,z) (i hz)
    c.neq c.no_reverse (Ne.symm c.next.neq) u0 nz d (s.go c z hz) (s.back c z hz)

theorem Routed.crossings (s : Routed E I O H F B e) (v : Valid E) (q : Rich E M O u)
    (i : I ⊆ M) (o : O ⊆ M) (op : 0 < mass O) (u0 : 0 ≤ u) (e0 : 0 ≤ e) :
    ∃ U, Leaves E I O F B (starRate e u) U := by
  let a := s.root v q i o op u0 e0
  classical
  let U (c : Role) (z : Fin b) : Matrix b :=
    if hz : z ∈ I then Classical.choose (a c z hz) else fun _ _ => 0
  refine ⟨U,?_⟩
  constructor
  intro c z hz
  rw [show U c z = Classical.choose (a c z hz) by simp [U,hz]]
  exact Classical.choose_spec (a c z hz)

end BHPT.PathCase.Engine
