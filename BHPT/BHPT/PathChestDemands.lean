module
public import BHPT.PathChestPeaks

@[expose] public section

/-! Solving three prescribed signed projections simultaneously.
Fixing z reduces the YZ and ZX demands to a transport in the
z-link of XY. The unmatched XY matrix is necessarily a kernel. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X : List (Fin b)} {u e : Rat}
  {XY YZ ZX : Matrix b}

/-- A cyclic list of weighted directed edges. Each of the three
weight matrices may be signed, but all opposite margins agree. -/
structure Coherent (X : List (Fin b)) (XY YZ ZX : Matrix b) : Prop where
  first : ∀ x ∈ X, total X (XY x) = total X (fun z => ZX z x)
  second : ∀ y ∈ X, total X (YZ y) = total X (fun x => XY x y)
  third : ∀ z ∈ X, total X (ZX z) = total X (fun y => YZ y z)

/-- A single supported matrix on two successive roles. -/
structure EdgeError (E : ArcStock b) (X : List (Fin b)) (c : Role)
    (e : Rat) (R : Matrix b) : Prop where
  bound : ∀ x ∈ X, ∀ y ∈ X, Small e (R x y)
  fits : ∀ x ∈ X, ∀ y ∈ X, contact E c c.next x y ≠ true → R x y = 0

def starRate (e u : Rat) := 9*(u*e)*(u*u)
def star (E : ArcStock b) (z : Fin b) :=
  through E (.z,z) .x .y

theorem solve_star (v : Valid E) (q : Rich E M X u) (ins : X ⊆ M)
    (xp : 0 < mass X) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (h : Coherent X XY YZ ZX)
    (f : EdgeError E X .y e YZ) (g : EdgeError E X .z e ZX)
    (z : Fin b) (hz : z ∈ X) :
    ∃ W, Solution X X (star E z) (ZX z) (fun y => YZ y z)
      (starRate e u / mass X) W := by
  have d : Demand X X (ZX z) (fun y => YZ y z) (e / mass X) := by
    refine ⟨h.third _ hz,?_,?_⟩
    · intro x hx;rw [anchored X xp];exact g.bound _ hz _ hx
    · intro y hy;rw [anchored X xp];exact f.bound _ hy _ hz
  have zx (x : Fin b) (hx : x ∈ X) (no : linked E (Role.x,x) (.z,z) ≠ true) :
      ZX z x = 0 := by
    apply g.fits z hz x hx
    rw [contact,symm_link];exact no
  have yz (y : Fin b) (hy : y ∈ X) (no : linked E (Role.y,y) (.z,z) ≠ true) :
      YZ y z = 0 := f.fits y hy z hz no
  have nz : 0 ≤ e/mass X := by
    rw [Rat.div_def];exact Rat.mul_nonneg e0 (Rat.le_of_lt (Rat.inv_pos.mpr xp))
  have fee : 9*(u*(e/mass X))*(u*u) = starRate e u / mass X := by
    unfold starRate; simp only [Rat.div_def];grind
  rw [←fee]
  exact triangle_route (c:=.x) (d:=.y) v q ins xp (.z,z) (ins hz)
    (by simp) (by simp) (by decide) u0 nz d zx yz

abbrev Volume (b : Nat) := Fin b → Fin b → Fin b → Rat

structure Fan (E : ArcStock b) (X : List (Fin b)) (YZ ZX : Matrix b)
    (d : Rat) (W : Volume b) : Prop where
  entry : ∀ z ∈ X, Solution X X (star E z) (ZX z) (fun y => YZ y z)
    (d / mass X) (fun x y => W x y z)

theorem solve_fan (v : Valid E) (q : Rich E M X u) (ins : X ⊆ M)
    (xp : 0 < mass X) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (h : Coherent X XY YZ ZX)
    (f : EdgeError E X .y e YZ) (g : EdgeError E X .z e ZX) :
    ∃ W, Fan E X YZ ZX (starRate e u) W := by
  let a := solve_star v q ins xp u0 e0 h f g
  classical
  let W (z : Fin b) : Matrix b :=
    if hz : z ∈ X then Classical.choose (a z hz) else fun _ _ => 0
  refine ⟨(fun x y z => W z x y),?_⟩
  constructor
  intro z hz
  change Solution _ _ _ _ _ _ (W z)
  rw [show W z = Classical.choose (a z hz) by simp [W,hz]]
  exact Classical.choose_spec (a z hz)

end BHPT.PathCase.Engine
