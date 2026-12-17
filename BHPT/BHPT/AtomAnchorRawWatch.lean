module
public import BHPT.AtomAnchorActualWatch
public import BHPT.AtomRationalGrid

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}

abbrev RawValue (D : AtomDecomposition F K) (v : Nat) (O : Fin g→List (Fin v))
    (E : List (Edge v)) :=
  NativeAnchorState D v O E→Fin g→Fin v→Rat

abbrev PastValue (D : AtomDecomposition F K) (v : Nat) (O : Fin g→List (Fin v))
    (E : List (Edge v)) :=
  NativeAnchorState D v O E→Fin g→Rat

def fixedRow {A : NativeAnchorState D v O E} {i hk} (R : A.cur.AnchorRow i hk p) :
    RevealStep v p :=
  ⟨fun _ => R.mass,fun _ y => (R.bounds y).1,fun _ => R.total,fun _ y => (R.bounds y).2⟩

def rowMean {A : NativeAnchorState D v O E} {i hk} (R : A.cur.AnchorRow i hk p)
    (f : Fin v→Rat) : Rat := revealAverage (fixedRow R) [] f

def rawCells (f : RawValue D v O E) : ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)}, NativeAnchorRun good p A W→List Rat
  | _,_,.finish _ _ => []
  | _,_,.draw A i _ _ row next =>
      (List.finRange v).map (fun x => f A i x-rowMean row (f A i))++
      (List.finRange v).flatMap (fun x => if z : 0<row.mass x then rawCells f (next x z) else [])

def rawCalibration (f : RawValue D v O E) (b V : PastValue D v O E) (s : Rat) :
    ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)},NativeAnchorRun good p A W→Prop
  | _,_,.finish _ _ => True
  | _,_,.draw A i _ _ row next =>
      (∀ u,Box (f A i u-rowMean row (f A i)) (b A i)) ∧
      b A i*s≤1/2 ∧
      0≤V A i ∧
      (let μ := rowMean row (f A i); rowMean row (fun u => (f A i u-μ)*(f A i u-μ))≤V A i) ∧
      ∀ u,∀ z : 0<row.mass u,rawCalibration f b V s (next u z)

def rawResidual (f : RawValue D v O E) : ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)},NativeAnchorRun good p A W→Trace v→Rat
  | _,_,.finish _ _,_ => 0
  | _,_,.draw _ _ _ _ _ _,[] => 0
  | _,_,.draw A i _ _ row next,u::tr =>
      if z : 0<row.mass u then f A i u-rowMean row (f A i)+rawResidual f (next u z) tr else 0

def rawVariance (V : PastValue D v O E) : ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)},NativeAnchorRun good p A W→Trace v→Rat
  | _,_,.finish _ _,_ => 0
  | _,_,.draw _ _ _ _ _ _,[] => 0
  | _,_,.draw A i _ _ row next,u::tr => if z : 0<row.mass u then V A i+rawVariance V (next u z) tr else 0

structure NativeRawProof {A : NativeAnchorState D v O E} {W : List (Fin g)} (R : NativeAnchorRun good p A W) (f : RawValue D v O E)
    (V : PastValue D v O E) (s : Rat) (k : Nat) where
  watch : ActualWatch (s/(k:Rat)) R
  centered : ∀ tr,watch.reached tr→((watch.ledger tr).1:Rat)=(k:Rat)*rawResidual f R tr
  variance : ∀ tr,watch.reached tr→(watch.ledger tr).2.sum=2*s*s*rawVariance V R tr

noncomputable def native_raw_proof (f : RawValue D v O E) (b V : PastValue D v O E)
    (s : Rat) (s0 : 0≤s) (k : Nat) (k0 : 0<k) :
    ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)} (R : NativeAnchorRun good p A W),
      rawCalibration f b V s R→(∀ c∈rawCells f R,(cut k c:Rat)=(k:Rat)*c)→
        NativeRawProof R f V s k
  | _,_,.finish _ _,_,_ =>
      ⟨ActualWatch.finish,fun _ _ => by simp [ActualWatch.ledger,rawResidual,Rat.mul_zero],
        fun _ _ => by simp [ActualWatch.ledger,rawVariance,Rat.mul_zero]⟩
  | _,_,.draw A i W hk row next,cal,grid => by
    let watch : RationalWatch v p := ⟨fixedRow row,fun _ => f A i⟩
    have Q (x : Fin v) : (cut k (f A i x-rowMean row (f A i)):Rat)=
        (k:Rat)*(f A i x-rowMean row (f A i)) :=
      grid _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
    let stage := rationalWatchStage watch 0 k k0 s s0 (fun _ => b A i) (fun _ => V A i)
      (fun _ x _ => Q x) (fun _ x _ => cal.1 x)
      (fun _ _ => cal.2.1) (fun _ _ => cal.2.2.1) (fun _ _ => cal.2.2.2.1)
    let sub (u : Fin v) (z : 0<row.mass u) := native_raw_proof f b V s s0 k k0 (next u z)
      (cal.2.2.2.2 u z) (fun a m =>
        grid a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,List.mem_finRange _,
          by rw [dite_eq_left z]; exact m⟩)))
    let X : ActualWatch (s/(k:Rat)) (NativeAnchorRun.draw A i W hk row next) :=
      ActualWatch.draw stage rfl (fun u z => (sub u z).watch)
    refine ⟨X,?_,?_⟩
    · intro tr live
      cases tr with
      | nil => exact False.elim live
      | cons x tr =>
        obtain ⟨z,tail⟩ := live
        have trail := (sub x z).centered tr tail
        have exactJ : (stage.jump [] x:Rat)=(k:Rat)*(f A i x-rowMean row (f A i)) := Q x
        have shape : X.ledger (x::tr)=
            (stage.jump [] x+((sub x z).watch.ledger tr).1,stage.credit []::((sub x z).watch.ledger tr).2) := by
          simp only [X,ActualWatch.ledger,dite_eq_left z]
        rw [shape]
        simp only [Rat.intCast_add,exactJ,trail,rawResidual,dite_eq_left z,Rat.mul_add]
    · intro tr live
      cases tr with
      | nil => exact False.elim live
      | cons x tr =>
        obtain ⟨z,tail⟩ := live
        have trail := (sub x z).variance tr tail
        have exactK : stage.credit []=2*s*s*V A i := by
          have Kpos := Rat.natCast_pos.mpr k0
          have inv := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt Kpos)
          change 2*(s/(k:Rat))*(s/(k:Rat))*((k:Rat)*(k:Rat)*V A i)=_
          simp only [Rat.div_def] at *
          grind
        have shape : X.ledger (x::tr)=
            (stage.jump [] x+((sub x z).watch.ledger tr).1,stage.credit []::((sub x z).watch.ledger tr).2) := by
          simp only [X,ActualWatch.ledger,dite_eq_left z]
        rw [shape]
        simp only [List.sum_cons,exactK,trail,rawVariance,dite_eq_left z,Rat.mul_add]

theorem native_grid {A : NativeAnchorState D v O E} {W : List (Fin g)} (R : NativeAnchorRun good p A W) (f : RawValue D v O E) :
    ∃ k : Nat,0<k ∧ ∀ x∈rawCells f R,(cut k x:Rat)=(k:Rat)*x := by
  obtain ⟨k,k0,grid⟩ := finite_clear (rawCells f R)
  exact ⟨k,k0,grid⟩

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
