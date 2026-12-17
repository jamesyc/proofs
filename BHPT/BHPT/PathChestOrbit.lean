module
public import BHPT.PathChestCodegree

@[expose] public section

/-! The payment on a candidate does not depend on the starting
position. It vanishes on any triangle with two inner positions. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b : Nat}

def orbit (I : List (Fin b)) (U : Pages b) (W : Volume b)
    (c : Role) (x y z : Fin b) : Rat :=
  if x ∈ I then
    if y ∈ I ∨ z ∈ I then 0 else U c x y z
  else if y ∈ I then
    if z ∈ I then 0 else U c.next y z x
  else if z ∈ I then U c.prev z x y else spin W c x y z

theorem orbit_turn (I : List (Fin b)) (U : Pages b) (W : Volume b)
    (c : Role) (x y z : Fin b) :
    orbit I U W c.next y z x = orbit I U W c x y z := by
  unfold orbit
  rw [c.next_prev,spin_next]
  simp only [Role.prev]
  grind

def payment (I : List (Fin b)) (U : Pages b) (W : Volume b)
    (d : Trio b) : Rat := orbit I U W .x d.1 d.2.1 d.2.2

theorem payment_rotate (I : List (Fin b)) (U : Pages b) (W : Volume b)
    (c : Role) (x y z : Fin b) :
    payment I U W (rotate c x y z) = orbit I U W c x y z := by
  cases c with
  | x => rfl
  | y => exact (orbit_turn I U W .x z x y).symm
  | z => exact orbit_turn I U W .z x y z

structure Split (v : Data b) : Prop where
  simple : (v.I ++ v.O).Nodup
  smaller : mass v.I ≤ mass v.O

variable {v : Data b} {x y z : Fin b}
  {k l : Rat} {P : Pages b} {Q : Volume b} {IO OI : Sheets b}

theorem Split.not_inner (s : Split v) (h : x ∈ v.O) : x ∉ v.I :=
  fun hin => (List.nodup_append.mp s.simple).2.2 x hin x h rfl

theorem Split.double (s : Split v) : mass (v.I ++ v.O) ≤ 2*mass v.O := by
  have a := s.smaller
  rw [show mass (v.I ++ v.O) = mass v.I + mass v.O by
    simp only [mass,List.length_append,Rat.natCast_add]]
  grind

theorem outside_payment (s : Split v) (hx : x ∈ v.O) (hy : y ∈ v.O)
    (hz : z ∈ v.O) (U : Pages b) (W : Volume b) (c : Role) :
    payment v.I U W (rotate c x y z) = spin W c x y z := by
  simp [payment_rotate,orbit,s.not_inner hx,s.not_inner hy,s.not_inner hz]

theorem inside_payment (s : Split v) (hx : x ∈ v.I) (hy : y ∈ v.O)
    (hz : z ∈ v.O) (U : Pages b) (W : Volume b) (c : Role) :
    payment v.I U W (rotate c x y z) = U c x y z := by
  simp [payment_rotate,orbit,hx,s.not_inner hy,s.not_inner hz]

theorem invalid_payment (I : List (Fin b)) (hx : x ∈ I) (hy : y ∈ I)
    (z : Fin b) (U : Pages b) (W : Volume b) (c : Role) :
    payment I U W (rotate c x y z) = 0 := by
  simp [payment_rotate,orbit,hx,hy]

theorem full_value (s : Split v) (a : Fractional v k l IO OI P Q)
    {d : Trio b} (hd : d ∈ cells (v.I ++ v.O)) :
    payment v.I P Q d = 0 ∨
      ∃ r, AtRate v k l r (boundary v.E .x d.1 d.2.1 d.2.2) (payment v.I P Q d) := by
  obtain ⟨x,y,z⟩ := d
  rw [cells,grid_mem,grid_mem] at hd
  rcases hd with ⟨hx,hy,hz⟩
  rcases List.mem_append.mp hx with hx|hx
  · by_cases hy' : y ∈ v.I ∨ z ∈ v.I
    · left; simp [payment,orbit,hx,hy']
    right
    have hyO : y ∈ v.O := (List.mem_append.mp hy).resolve_left (fun h => hy' (.inl h))
    have hzO : z ∈ v.O := (List.mem_append.mp hz).resolve_left (fun h => hy' (.inr h))
    refine ⟨true,?_⟩
    simpa [payment,orbit,hx,hy'] using a.crossing .x x hx y hyO z hzO
  rcases List.mem_append.mp hy with hy|hy
  · rcases List.mem_append.mp hz with hz|hz
    · left;simp [payment,orbit,s.not_inner hx,hy,hz]
    right
    refine ⟨true,?_⟩
    have t := a.crossing Role.x.next y hy z hz x hx
    rw [boundary_turn] at t
    simpa [payment,orbit,s.not_inner hx,s.not_inner hz,hy] using t
  rcases List.mem_append.mp hz with hz|hz
  · right
    refine ⟨true,?_⟩
    have t := a.crossing Role.x.next.next z hz x hx y hy
    rw [boundary_turn,boundary_turn] at t
    simpa [payment,orbit,s.not_inner hx,s.not_inner hy,hz,Role.prev] using t
  · right
    refine ⟨false,?_⟩
    simpa [payment,orbit,s.not_inner hx,s.not_inner hy,s.not_inner hz,spin] using
      a.outside x hx y hy z hz

end BHPT.PathCase.Engine.Round
