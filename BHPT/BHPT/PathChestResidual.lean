module
public import BHPT.PathChestSheets

@[expose] public section

/-! Subtracting the solved inner stars leaves precisely a
conserved three-projection problem on the outer layer. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {I O : List (Fin b)}
  {H F B : Sheets b} {U : Pages b} {d e : Rat}

def advanced (I : List (Fin b)) (H : Sheets b) (U : Pages b) : Sheets b :=
  fun c x y => H c x y - total I (fun z => U c.prev z x y)

theorem prev_prev (c : Role) : c.prev.prev = c.next := by
  cases c <;> rfl

namespace Leaves
variable (s : Leaves E I O F B d U)
include s

theorem rows (c : Role) (x : Fin b) (hx : x ∈ O) :
    total O (advanced I H U c x) =
      total O (H c x) - total I (fun z => F c.prev z x) := by
  unfold advanced
  rw [sub_total,swap_total O I (fun y z => U c.prev z x y)]
  exact congrArg (total O (H c x) - ·) (total_eq (fun z hz =>
    (s.entry c.prev z hz).margins.rows x hx))

theorem cols (c : Role) (x : Fin b) (hx : x ∈ O) :
    total O (fun y => advanced I H U c.prev y x) =
      total O (fun y => H c.prev y x) - total I (fun z => B c.next z x) := by
  unfold advanced
  simp only [prev_prev]
  rw [sub_total,swap_total O I (fun y z => U c.next z y x)]
  exact congrArg (total O (fun y => H c.prev y x) - ·) (total_eq (fun z hz =>
    (s.entry c.next z hz).margins.cols x hx))

theorem flow (h : Conserved I O H F B) (c : Role) (x : Fin b) (hx : x ∈ O) :
    total O (advanced I H U c x) = total O (fun y => advanced I H U c.prev y x) := by
  rw [s.rows c x hx,s.cols c x hx]
  have a := h.outer c x hx
  grind

theorem balanced (h : Conserved I O H F B) :
    Coherent O (advanced I H U .x) (advanced I H U .y) (advanced I H U .z) :=
  ⟨s.flow h .x,s.flow h .y,s.flow h .z⟩

theorem estimate (op : 0 < mass O) (weak : mass I ≤ mass O)
    (d0 : 0 ≤ d) (c : Role)
    (x : Fin b) (hx : x ∈ O) (y : Fin b) (hy : y ∈ O) :
    Small d (total I (fun z => U c z x y)) := by
  have k := total_small (L:=I) (f:=fun z => U c z x y)
    (fun z hz => (s.entry c z hz).small x hx y hy)
  have h : 0 ≤ d / mass O := by
    rw [Rat.div_def];exact Rat.mul_nonneg d0 (Rat.le_of_lt (Rat.inv_pos.mpr op))
  have a := Rat.mul_le_mul_of_nonneg_right weak h
  rw [anchored O op] at a
  exact k.absorb a

theorem remaining (h : Routed E I O H F B e) (op : 0 < mass O)
    (weak : mass I ≤ mass O) (d0 : 0 ≤ d) (c : Role) :
    EdgeError E O c (e+d) (advanced I H U c) := by
  constructor
  · intro x hx y hy
    exact ((h.middle c).bound _ hx _ hy).sub (s.estimate op weak d0 c.prev x hx y hy)
  · intro x hx y hy no
    have r (z : Fin b) (hz : z ∈ I) : U c.prev z x y = 0 := by
      apply (s.entry c.prev z hz).edges _ hx _ hy
      simp [boundary,through,prev_prev,c.prev_next,no]
    rw [advanced,(h.middle c).fits _ hx _ hy no,total_zero r,Rat.sub_self]

end Leaves
end BHPT.PathCase.Engine
