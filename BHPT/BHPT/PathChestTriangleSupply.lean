module
public import BHPT.PathChestWindowCost

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

open Price
variable {t P Q r H n : Nat}

theorem calibrated_supply (M : MaskCounts C t P Q r H) (rSmall : r ≤ b)
    (pairs : SidePairs C H r) (hp : 0 ≤ p ∧ p ≤ 1) (scale : Magnitude k n)
    (thick : 1 ≤ k*p) (unit : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1)
    (base : RawLinks C p (initial k n)) (guest : MixedLinks C p δ (initial k n))
    (prec : physicalPrecision t k n ≤ H) (big : physicalCut t k n ≤ b) (floor : 10 ≤ b) :
    ∃ L : List (Triangle b), C.Physical L ∧ CalibratedMarks C p δ n ((k:Rat)*k) L := by
  obtain ⟨A,I,O,V,Z,R,frame,mixed,reg,q,get⟩ :=
    measured_physical M rSmall pairs hp scale thick base guest prec big
  have part := q.first.step.part
  obtain ⟨L,K,completed,receipt⟩ := get (menu C O) (proper C part)
    (short C part floor M.hierarchy.guests)
  have scale' := plain scale.pos scale.base scale.thin hp thick
  have start : 0 < (plan k n).T := Nat.mul_pos (wp k n) (denom_pos k scale.base)
  have large : engineCut n (plan k n).m (initial k n) (2*k^8) ≤ b :=
    Nat.le_trans (Nat.le_max_right ..) big
  exact ⟨L++K,frame.physical completed,
    full_marks scale' start frame completed reg mixed unit q large receipt⟩


end BHPT.PathCase.Engine.Measure
