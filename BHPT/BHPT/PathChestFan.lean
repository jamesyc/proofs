module
public import BHPT.PathChestDemands

@[expose] public section

/-! The remaining pair has vanishing opposite-face sums and an
entry bound, both obtained by summing over the actual link fans. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {X : List (Fin b)} {d e : Rat}
  {XY YZ ZX : Matrix b} {W : Volume b}

def remainder (X : List (Fin b)) (R : Matrix b) (W : Volume b) : Matrix b :=
  fun x y => R x y - total X (W x y)

def present (E : ArcStock b) (x y z : Fin b) : Prop :=
  contact E .x .y x y ∧ contact E .x .z x z ∧ contact E .y .z y z

theorem star_iff (E : ArcStock b) (x y z : Fin b) :
    star E z x y ↔ present E x y z := by
  simp [star,through,present,contact]
  <;> grind

namespace Fan
variable (q : Fan E X YZ ZX d W)
include q

theorem yz (y : Fin b) (hy : y ∈ X) (z : Fin b) (hz : z ∈ X) :
    total X (fun x => W x y z) = YZ y z :=
  (q.entry z hz).margins.cols y hy

theorem zx (z : Fin b) (hz : z ∈ X) (x : Fin b) (hx : x ∈ X) :
    total X (W x · z) = ZX z x :=
  (q.entry z hz).margins.rows x hx

theorem size (xp : 0 < mass X)
    (x : Fin b) (hx : x ∈ X) (y : Fin b) (hy : y ∈ X) (z : Fin b) (hz : z ∈ X) :
    Small d (mass X * W x y z) := by
  have k := ((q.entry z hz).small _ hx _ hy).scale (mass0 X)
  rw [anchored X xp] at k; exact k

theorem fits (x : Fin b) (hx : x ∈ X) (y : Fin b) (hy : y ∈ X)
    (z : Fin b) (hz : z ∈ X) (off : ¬ present E x y z) : W x y z = 0 :=
  (q.entry z hz).edges _ hx _ hy (fun h => off ((star_iff E x y z).mp h))

theorem rows (h : Coherent X XY YZ ZX)
    (x : Fin b) (hx : x ∈ X) :
    total X (remainder X XY W x) = 0 := by
  unfold remainder;rw [sub_total,h.first _ hx,swap_total X X (W x)]
  rw [total_eq (f:=fun z => total X (fun y => W x y z))
      (g:=fun z => ZX z x) (fun z hz => q.zx z hz x hx),Rat.sub_self]

theorem cols (h : Coherent X XY YZ ZX)
    (y : Fin b) (hy : y ∈ X) :
    total X (fun x => remainder X XY W x y) = 0 := by
  unfold remainder;rw [sub_total,←h.second _ hy,swap_total X X (fun x z => W x y z)]
  rw [total_eq (f:=fun z => total X (fun x => W x y z))
      (g:=YZ y) (fun z hz => q.yz y hy z hz),Rat.sub_self]

theorem kernel (xp : 0 < mass X) (h : Coherent X XY YZ ZX)
    (a : EdgeError E X .x e XY) :
    Kernel X X (contact E .x .y) (e+d) (remainder X XY W) := by
  refine ⟨⟨q.rows h,q.cols h⟩,?_,?_⟩
  · intro x hx y hy
    exact (a.bound _ hx _ hy).sub (small_average xp (q.size xp x hx y hy))
  · intro x hx y hy off
    have s (z : Fin b) (hz : z ∈ X) : W x y z = 0 :=
      q.fits _ hx _ hy _ hz (fun t => off t.1)
    rw [remainder,a.fits _ hx _ hy off,total_zero s,Rat.sub_self]

end Fan
end BHPT.PathCase.Engine
