module
public import BHPT.PathChestRetention

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! Parameters and numerical obligations for a whole tower.  The
per-layer arithmetic sees only the sizes of I,O and the chosen next
part Z. There is no graph hypothesis or matching conclusion in the
choice of parameters. -/

structure Scale where
  k : Nat
  a : Nat
  m : Nat
  t : Nat
  R : Nat
  T : Nat
  ρ : Rat
  η : Rat

namespace Scale
variable (s : Scale)

def fine := 2*(s.T:Rat)⁻¹
def tol := 3*(s.t:Rat)⁻¹
def first := 3*(s.T:Rat)⁻¹
def price := s.ρ * levelGap s.k s.t
def view (X : ArcStock b) (I O : List (Fin b)) (p : Rat) : Data b :=
  ⟨X,I,O,p,s.ρ⟩
def billSize (I O : List (Fin b)) := s.η * mass (I++O)
def toll (I O : List (Fin b)) :=
  2*(s.ρ*mass O+(s.billSize I O+mass O*s.price))

structure WideEnough (I O : List (Fin b)) : Prop where
  lo : s.m ≤ I.length
  size : I.length+O.length ≤ 2*s.a*I.length
  left : I.length ≤ O.length

structure Checked (v : Data b) (Z : List (Fin b)) : Prop where
  supply : Supply v Z (s.billSize v.I v.O) s.price s.tol s.k
  room : ample v (s.billSize v.I v.O) s.price s.tol
  carry : 16*s.toll v.I v.O * (2*(s.a:Rat)) + s.fine*mass v.I ≤ s.tol*mass v.I
  margin : s.fine ≤ s.tol

structure Calibrated (p : Rat) : Prop where
  base : 6 ≤ s.a
  nonempty : 0 < s.m
  big : precision s.k s.R ≤ s.t
  starts : sweepCut s.k s.η ≤ s.m
  density : 0 ≤ p ∧ p ≤ 1
  thick : 1 ≤ (s.k:Rat)*p
  rate : 0 < s.ρ
  thin : 2*s.ρ ≤ 1
  cost : 0 < s.η
  gap : 0 ≤ s.price
  initial : s.first ≤ s.tol
  deeper : s.fine ≤ s.ρ*s.tol
  checked : ∀ {b : Nat} (E : ArcStock b) {I O Z : List (Fin b)},
    s.WideEnough I O → SmallPart s.a I Z → s.Checked (s.view E I O p) Z

end Scale

variable {s : Scale}
theorem scale_size (m : s.Calibrated p) (l : Layer E s.a s.m p d M I O) :
    s.WideEnough I O := by
  have h := Nat.le_trans (Nat.mul_le_mul_right I.length m.base) l.step.upper
  have k := l.step.split
  exact ⟨l.ample,by rw [k];exact l.step.ratio,by omega⟩

theorem Scale.Calibrated.toll_nonneg (m : s.Calibrated p) (I O : List (Fin b)) :
    0 ≤ s.toll I O :=
  Rat.mul_nonneg (by decide) (Rat.add_nonneg
    (Rat.mul_nonneg (Rat.le_of_lt m.rate) (mass0 _))
    (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt m.cost) (mass0 _))
      (Rat.mul_nonneg (mass0 _) m.gap)))

theorem Scale.Checked.transport (m : s.Calibrated p)
    (c : s.Checked (s.view X I O p) Z) (len : I.length ≤ 2*s.a*L.length) :
    16*s.toll I O + s.fine*mass L ≤ s.tol*mass L := by
  have a : 0 < (s.a:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (by decide) m.base)
  have a2 : 0 < 2*(s.a:Rat) := by grind
  have len' : mass I ≤ 2*(s.a:Rat)*mass L := by
    have h := Rat.natCast_le_natCast.mpr len
    rwa [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at h
  have h := Rat.mul_le_mul_of_nonneg_right c.margin (mass0 L)
  have r := Rat.mul_le_mul_of_nonneg_left len'
    (show 0 ≤ s.tol-s.fine from by have := c.margin;grind)
  have t : 16*s.toll I O*(2*(s.a:Rat))+s.fine*mass I ≤ s.tol*mass I := c.carry
  apply Rat.le_of_mul_le_mul_left _ a2
  grind only

end BHPT.PathCase.Engine.Cascade
