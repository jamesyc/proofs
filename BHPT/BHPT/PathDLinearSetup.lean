module
public import BHPT.PathDLinearPay

@[expose] public section

/-! The row mass is p times its measured eligible stock. The same p
works on every address; concentration and exact trimming cover every
variation of that stock inside the stated numerical interval. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

open DLaw

structure Draw (b j q : Nat) (F p ξ : Rat) where
  N : Nat
  K : Nat
  ε : Rat
  excess : Nat
  drop : Nat
  positive : 0<ε
  large : rawCutoff K ε (1+(4:Rat)*1)≤N
  width : b≤N
  height : j≤N
  size : j+(rowsCap j b+colsCap b)≤N^K
  p0 : 0≤p
  p1 : p≤1
  some : 0<F*F*(b:Rat)-ξ
  low : (q:Rat)+ε*(N:Rat)≤p*(F*F*(b:Rat)-ξ)
  high : p*(F*F*(b:Rat)+ξ)+ε*(N:Rat)≤((q+excess:Nat):Rat)
  money : j*excess<(q+1)*drop

variable {D} {F d p ξ g : Rat}

theorem eligible_length (C0 : Measured D F d ξ g) (i : Fin j) :
    Near ((eligible D i).length:Rat) (F*F*(b:Rat)) ξ := by
  have u : Admissible (b:=b) .x [] := by simp [Admissible]
  have e := C0.row i .x [] u (by simp) .z
  have a : rowHits D i (lane L G .x []) .z = ((eligible D i).length:Rat) := by
    rw [rowHits,tallyAt,List.countP_eq_length_filter]
    have same : (List.finRange b).filter (fun x => lane L G .x [] x && both D i x .z)=eligible D i := by
      unfold eligible SideLayout.eligible
      apply congrArg (fun m => (List.finRange b).filter m)
      funext x
      rfl
    rw [same]
  rw [a] at e
  simpa only [baseSize,List.length_nil,Rat.pow_zero,Rat.one_mul,incoming] using e

def massAt (D : DBook I L G j q) (p : Rat) (i : Fin j) :=
  p*((eligible D i).length:Rat)

theorem positive_supply (A : Draw b j q F p ξ) (C0 : Measured D F d ξ g)
    (i : Fin j) : 0<(eligible D i).length := by
  have h := (eligible_length C0 i).down
  have l := A.some
  exact Rat.natCast_pos.mp (by grind only)

theorem rate_flat (A : Draw b j q F p ξ) (C0 : Measured D F d ξ g)
    (a : DPair.Address j b) : rowLaw (eligible D) (massAt D p) a=p := by
  have h := Rat.natCast_pos.mpr (positive_supply A C0 a.1)
  rw [rowLaw,massAt,Rat.div_def,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt h),Rat.mul_one]

def draw (A : Draw b j q F p ξ) (C0 : Measured D F d ξ g) :
    Resources (eligible D) q := by
  have N0 : 0<(A.N:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le
    (Nat.pow_pos (by decide)) A.large)
  have hz := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  refine ⟨A.N,A.K,A.ε,massAt D p,A.excess,A.drop,A.positive,A.large,A.width,A.height,
    positive_supply A C0,?_,?_,?_,A.money⟩
  · intro a
    rw [rate_flat A C0]
    exact ⟨A.p0,A.p1⟩
  · intro i
    have l := (eligible_length C0 i).down
    have h := Rat.mul_le_mul_of_nonneg_left
      (show F*F*(b:Rat)-ξ≤((eligible D i).length:Rat) by grind only) A.p0
    have u := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans A.low h) hz
    rwa [Rat.add_mul,Rat.mul_assoc A.ε,Rat.mul_inv_cancel _ (Rat.ne_of_gt N0),Rat.mul_one] at u
  · intro i
    have h := Rat.mul_le_mul_of_nonneg_left (eligible_length C0 i).up A.p0
    have u := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (Rat.add_le_add_right.mpr h) A.high) hz
    rwa [Rat.add_mul,Rat.mul_assoc A.ε,Rat.mul_inv_cancel _ (Rat.ne_of_gt N0),Rat.mul_one] at u

end BHPT.PathCase.StageG.Arm
