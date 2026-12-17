module
public import BHPT.PathChestFan

@[expose] public section

/-! Complete three-projection lifting theorem. A regular layer
is sufficient, with no a priori fractional triangle decomposition
assumed. All arithmetic is over signed rationals. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X : List (Fin b)} {e u d f : Rat}
  {XY YZ ZX : Matrix b} {W J : Volume b}

structure Lifting (E : ArcStock b) (X : List (Fin b)) (XY YZ ZX : Matrix b)
    (d : Rat) (W : Volume b) : Prop where
  xy : ∀ x ∈ X, ∀ y ∈ X, total X (W x y) = XY x y
  yz : ∀ y ∈ X, ∀ z ∈ X, total X (fun x => W x y z) = YZ y z
  zx : ∀ z ∈ X, ∀ x ∈ X, total X (fun y => W x y z) = ZX z x
  bound : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Small d (mass X * W x y z)
  fits : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ¬ present E x y z → W x y z = 0

theorem Fan.lift (q : Fan E X YZ ZX d W) (xp : 0 < mass X)
    (p : Cone X X X (contact E .x .y) (contact E .x .z) (contact E .y .z)
      (remainder X XY W) f J) :
    Lifting E X XY YZ ZX (d+f) (fun x y z => W x y z + J x y z) := by
  constructor
  · intro x hx y hy
    rw [add_total,p.project _ hx _ hy,remainder];grind
  · intro y hy z hz
    rw [add_total,q.yz y hy z hz,(p.clear _ hz).cols _ hy,Rat.add_zero]
  · intro z hz x hx
    rw [add_total,q.zx _ hz _ hx,(p.clear _ hz).rows _ hx,Rat.add_zero]
  · intro x hx y hy z hz
    rw [Rat.mul_add]
    exact (q.size xp x hx y hy z hz).add (p.bound x hx y hy z hz)
  · intro x hx y hy z hz no
    rw [q.fits x hx y hy z hz no,p.fits x hx y hy z hz no,Rat.add_zero]

def liftRate (e u : Rat) := starRate e u + coneRate (e + starRate e u) u

theorem three_projections (v : Valid E) (q : Rich E M X u) (ins : X ⊆ M)
    (xp : 0 < mass X) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (h : Coherent X XY YZ ZX)
    (a : EdgeError E X .x e XY)
    (f : EdgeError E X .y e YZ) (g : EdgeError E X .z e ZX) :
    ∃ U, Lifting E X XY YZ ZX (liftRate e u) U := by
  obtain ⟨W,w⟩ := solve_fan v q ins xp u0 e0 h f g
  obtain ⟨J,j⟩ := field_cone (c:=.x) (d:=.y) (f:=.z) v q ins xp u0
    (by decide) (by decide) (by decide) (w.kernel xp h a)
  exact ⟨_, w.lift xp j⟩

end BHPT.PathCase.Engine
