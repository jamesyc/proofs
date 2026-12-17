module
public import BHPT.AtomDecompIpaid
public import BHPT.PathCaseTilt
public import BHPT.AtomEdgeLaw

@[expose] public section

/-! Form the actual parent-bias array. Laws on successive ordinary
vertices need not be the same in different atoms. A repeated parent
contributes once for each of its distinct marked children. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase PTilt Coins

variable {N n g w K l : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}

theorem first_avg (J : EdgeLaw N) (n0 : 0<N) : avg J.first=1 := by
  rw [avg,J.first_sum,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))]

theorem joint_row (J : EdgeLaw N) (x : Fin N) :
    avg (fun y => J.joint (x,y))=J.first x := by
  rw [avg,J.row_sum,Rat.mul_comm,Rat.div_def,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt x.isLt))),Rat.mul_one]

theorem joint_col (J : EdgeLaw N) (y : Fin N) :
    avg (fun x => J.joint (x,y))=J.second y :=
  joint_row J.swap y

def symmJoint (J : EdgeLaw N) (x y : Fin N) := (J.joint (x,y)+J.joint (y,x))/2

theorem symmJoint_symm (J : EdgeLaw N) (x y : Fin N) : symmJoint J x y=symmJoint J y x := by
  rw [symmJoint,symmJoint,Rat.add_comm]

theorem symmJoint_normal (J : EdgeLaw N) (n0 : 0<N) :
    avg (fun x => avg (symmJoint J x))=1 := by
  have e (x : Fin N) : avg (symmJoint J x)=(J.first x+J.second x)/2 := by
    unfold symmJoint
    rw [avg_div,avg_add,joint_row,joint_col]
  have q : avg J.second=1 := first_avg J.swap n0
  simp only [e]
  rw [avg_div,avg_add,first_avg J n0,q]
  grind

structure ParentLaws (C : Plans B) (N : Nat) where
  law : Tip C→EdgeLaw N
  secondary : Tip C→Bool

/-- The orientation and source are read on the retained ordinary
parent, neither on its marked child nor on the other endpoint. -/
noncomputable def Program.atParents {W : Batch F}
    (S : Program W K w l N) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))
    (J : (S.trim C high ok).body.Cell→EdgeLaw N)
    (second : (S.trim C high ok).body.Cell→Bool) : ParentLaws C N where
  law t := J (S.parent_cell C high ok t)
  secondary t := second (S.parent_cell C high ok t)

namespace ParentLaws
variable {C : Plans B} (A : ParentLaws C N)

def profile (t : Tip C) := if A.secondary t then (A.law t).second else (A.law t).first

def delta (L : List (Tip C)) (x : Fin N) :=
  (L.map fun t => A.profile t x-1).sum

theorem profile_avg (t : Tip C) (n0 : 0<N) : avg (A.profile t)=1 := by
  unfold profile
  split
  · exact first_avg (A.law t).swap n0
  · exact first_avg (A.law t) n0

theorem delta_avg (n0 : 0<N) (L : List (Tip C)) : avg (A.delta L)=0 := by
  induction L with
  | nil => exact avg_const n0 0
  | cons t L ih =>
    change avg (fun x => A.profile t x-1+A.delta L x)=0
    rw [avg_add,avg_sub,A.profile_avg t n0,avg_const n0,ih]
    grind

def shifted (k : Fin N→Rat) (t : Tip C) (x : Fin N) :=
  A.profile t x + if A.secondary t then 2*k x else 0

def uniformEdge (k : Fin N→Rat) (t : Tip C) (x y : Fin N) :=
  (A.shifted k t x + A.shifted k t y)/2

theorem shifted_mean (R : Input N) (x : Fin N) (t : Tip C) :
    A.shifted R.shift t x =
      if A.secondary t then avg (fun y => R.altered (fun a b => (A.law t).joint (a,b)) y x)
      else avg (R.altered (fun a b => (A.law t).joint (a,b)) x) := by
  rw [shifted,profile]
  cases h : A.secondary t <;>
    simp only [Bool.false_eq_true,↓reduceIte,R.altered_row,R.altered_column,
      joint_row,joint_col,Rat.add_zero]

theorem uniform_sum (k : Fin N→Rat) (L : List (Tip C)) (x y : Fin N) :
    (L.map (fun t => A.uniformEdge k t x y)).sum =
      (L.length:Rat) + (A.delta L x+A.delta L y)/2 +
        ((L.filter A.secondary).length:Rat)*(k x+k y) := by
  induction L with
  | nil => simp [delta]; grind
  | cons t L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change A.uniformEdge k t x y + _ =
      (((L.length+1:Nat):Rat))+
      ((A.profile t x-1+A.delta L x)+(A.profile t y-1+A.delta L y))/2+_
    unfold uniformEdge shifted
    cases h : A.secondary t <;>
      simp only [Bool.false_eq_true,↓reduceIte,List.filter_cons,h,List.length_cons,
        Rat.natCast_add,Rat.natCast_ofNat] <;> grind

end ParentLaws
end BHPT.AtomPrep.Parity
