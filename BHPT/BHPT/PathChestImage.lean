module
public import BHPT.PathChestDegreeBalance

@[expose] public section

/-! Projection of a signed weighting on the four types of
triangles: all outer, or one of the three possible inner roots. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {I O : List (Fin b)} {U : Pages b} {W : Volume b}

def spin (W : Volume b) : Pages b
  | .x => W
  | .y => fun y z x => W x y z
  | .z => fun z x y => W x y z

theorem spin_next (W : Volume b) (c : Role) (x y z : Fin b) :
    spin W c.next y z x = spin W c x y z := by cases c <;> rfl

def fibreOO (I O : List (Fin b)) (U : Pages b) (W : Volume b) : Sheets b :=
  fun c x y => total O (spin W c x y) + total I (fun z => U c.prev z x y)

def fibreIO (O : List (Fin b)) (U : Pages b) : Sheets b :=
  fun c z x => total O (U c z x)

def fibreOI (O : List (Fin b)) (U : Pages b) : Sheets b :=
  fun c z y => total O (fun x => U c z x y)

theorem spin_enter (O : List (Fin b)) (W : Volume b) (c : Role) (x : Fin b) :
    total O (fun y => total O (spin W c.prev y x)) =
      total O (fun y => total O (spin W c x y)) := by
  rw [swap_total O O (fun y z => spin W c.prev y x z)]
  apply total_eq
  intro z _
  apply total_eq
  intro y _
  rw [←spin_next W c.prev y x z,c.prev_next]

theorem outer_row (I O : List (Fin b)) (U : Pages b) (W : Volume b)
    (c : Role) (x : Fin b) :
    total O (fibreOO I O U W c x) =
      total O (fun y => total O (spin W c x y)) +
      total I (fun z => fibreIO O U c.prev z x) := by
  unfold fibreOO fibreIO
  rw [add_total,swap_total O I (fun y z => U c.prev z x y)]

theorem outer_col (I O : List (Fin b)) (U : Pages b) (W : Volume b)
    (c : Role) (x : Fin b) :
    total O (fun y => fibreOO I O U W c.prev y x) =
      total O (fun y => total O (spin W c x y)) +
      total I (fun z => fibreOI O U c.next z x) := by
  unfold fibreOO fibreOI
  simp only [prev_prev]
  rw [add_total,spin_enter,swap_total O I (fun y z => U c.next z y x)]

theorem conserves (I O : List (Fin b)) (U : Pages b) (W : Volume b) :
    Conserved I O (fibreOO I O U W) (fibreIO O U) (fibreOI O U) := by
  constructor
  · intro c z _;exact swap_total O O (U c z)
  · intro c x _
    rw [outer_row,outer_col];grind

def diff (R T : Sheets b) : Sheets b := fun c x y => R c x y - T c x y

theorem Conserved.subtract {H F B H' F' B' : Sheets b}
    (h : Conserved I O H F B) (g : Conserved I O H' F' B') :
    Conserved I O (diff H H') (diff F F') (diff B B') := by
  constructor
  · intro c z hz
    unfold diff
    simp only [sub_total,h.inner c z hz,g.inner c z hz]
  · intro c x hx
    have l := h.outer c x hx
    have r := g.outer c x hx
    unfold diff
    simp only [sub_total]
    grind

structure Projection (I O : List (Fin b)) (H F B : Sheets b)
    (U : Pages b) (W : Volume b) : Prop where
  oo : ∀ c, ∀ x ∈ O, ∀ y ∈ O, fibreOO I O U W c x y = H c x y
  io : ∀ c, ∀ z ∈ I, ∀ x ∈ O, fibreIO O U c z x = F c z x
  oi : ∀ c, ∀ z ∈ I, ∀ x ∈ O, fibreOI O U c z x = B c z x

theorem AllFaces.project {E : ArcStock b} {e u : Rat} {H F B : Sheets b}
    (q : AllFaces E I O H F B e u U W) : Projection I O H F B U W := by
  constructor
  · intro c x hx y hy
    have s : total O (spin W c x y) = advanced I H U c x y := by
      cases c
      · exact q.outside.xy _ hx _ hy
      · exact q.outside.yz _ hx _ hy
      · exact q.outside.zx _ hx _ hy
    rw [fibreOO,s,advanced];grind
  · intro c z hz x hx;exact (q.crossing.entry c z hz).margins.rows _ hx
  · intro c z hz y hy;exact (q.crossing.entry c z hz).margins.cols _ hy

end BHPT.PathCase.Engine
