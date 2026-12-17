module
public import BHPT.SmallCoreFractionalFactor

@[expose] public section

/-! The one-unit vertex intervals before dummy augmentation. Actual
edge-copy positions are retained as the first block of the new graph. -/
namespace BHPT.SmallCore

theorem series_split_fin (f : Fin (l+r)→Nat) :
    Series f=Series (fun i : Fin l => f (i.castAdd r))+
      Series (fun i : Fin r => f (i.natAdd l)) := by
  unfold Series
  rw [List.ofFn_add,List.sum_append]
  rfl

theorem series_addCases (f : Fin l→Nat) (g : Fin r→Nat) :
    Series (Fin.addCases f g) = Series f+Series g := by
  rw [series_split_fin]
  simp only [Fin.addCases_left,Fin.addCases_right]

namespace BipartiteCopies
variable {l r p : Nat} (G : BipartiteCopies l r p)

theorem weighted_left_series (w : Fin p→Nat) (x : Fin l) :
    G.weightedLeft w x=Series (fun e => if G.left e=x then w e else 0) := by
  simpa [mass,Series,List.finRange,List.map_ofFn,Function.comp_def] using
    (G.weighted_left_query w [x] (by simp))

theorem weighted_right_series (w : Fin p→Nat) (x : Fin r) :
    G.weightedRight w x=Series (fun e => if G.right e=x then w e else 0) := by
  simpa [mass,Series,List.finRange,List.map_ofFn,Function.comp_def] using
    (G.weighted_right_query w [x] (by simp))

theorem weighted_left_total (w : Fin p→Nat) : Series (G.weightedLeft w)=Series w := by
  simpa [mass,Series,List.finRange,List.map_ofFn,Function.comp_def] using
    (G.weighted_left_query w (List.finRange l) (List.nodup_finRange _))

theorem weighted_right_total (w : Fin p→Nat) : Series (G.weightedRight w)=Series w := by
  simpa [mass,Series,List.finRange,List.map_ofFn,Function.comp_def] using
    (G.weighted_right_query w (List.finRange r) (List.nodup_finRange _))

structure RoundBox (G : BipartiteCopies l r p) (w : Fin p→Nat) (D : Nat) where
  positive : 0<D
  limited : ∀ e,w e≤D
  lowLeft : Fin l→Nat
  highLeft : Fin l→Nat
  lowRight : Fin r→Nat
  highRight : Fin r→Nat
  leftWidth : ∀ a,lowLeft a≤highLeft a ∧ highLeft a≤lowLeft a+1
  rightWidth : ∀ b,lowRight b≤highRight b ∧ highRight b≤lowRight b+1
  leftBox : ∀ a,D*lowLeft a≤G.weightedLeft w a ∧ G.weightedLeft w a≤D*highLeft a
  rightBox : ∀ b,D*lowRight b≤G.weightedRight w b ∧ G.weightedRight w b≤D*highRight b

namespace RoundBox

variable {G : BipartiteCopies l r p} {w : Fin p→Nat} {D : Nat} (B : RoundBox G w D)

def excessLeft (a : Fin l) : Nat := D*B.highLeft a-G.weightedLeft w a
def excessRight (b : Fin r) : Nat := D*B.highRight b-G.weightedRight w b

theorem excess_left_cap (a : Fin l) : B.excessLeft a≤D := by
  have width := Nat.mul_le_mul_left D (B.leftWidth a).2
  rw [Nat.mul_succ] at width
  have range := B.leftBox a
  unfold excessLeft
  omega

theorem excess_right_cap (b : Fin r) : B.excessRight b≤D := by
  have width := Nat.mul_le_mul_left D (B.rightWidth b).2
  rw [Nat.mul_succ] at width
  have range := B.rightBox b
  unfold excessRight
  omega

theorem excess_left_frozen (a : Fin l) (h : ¬B.lowLeft a<B.highLeft a) : B.excessLeft a=0 := by
  have eq : B.lowLeft a=B.highLeft a := by have t := B.leftWidth a; omega
  have box := (B.leftBox a).1
  rw [eq] at box
  unfold excessLeft
  omega

theorem excess_right_frozen (b : Fin r) (h : ¬B.lowRight b<B.highRight b) : B.excessRight b=0 := by
  have eq : B.lowRight b=B.highRight b := by have t := B.rightWidth b; omega
  have box := (B.rightBox b).1
  rw [eq] at box
  unfold excessRight
  omega

theorem excess_left_row (a : Fin l) : G.weightedLeft w a+B.excessLeft a = D*B.highLeft a := by
  have bound := (B.leftBox a).2
  unfold excessLeft
  omega

theorem excess_right_row (b : Fin r) : G.weightedRight w b+B.excessRight b = D*B.highRight b := by
  have bound := (B.rightBox b).2
  unfold excessRight
  omega

theorem excess_left_total : Series w+Series B.excessLeft=D*Series B.highLeft := by
  rw [←G.weighted_left_total w,←series_add,←series_mul]
  exact congrArg Series (funext B.excess_left_row)

theorem excess_right_total : Series w+Series B.excessRight=D*Series B.highRight := by
  rw [←G.weighted_right_total w,←series_add,←series_mul]
  exact congrArg Series (funext B.excess_right_row)

/-- The domain is four consecutive ID classes: original edge copies,
left optionals, right optionals, and dummy--dummy copies. Nonavailable
optionals end at both dummies with zero fractional weight. Thus no
optional copy can bypass a frozen real endpoint's degree interval. -/
abbrev AugID (l r p : Nat) := Fin (p+(l+(r+p)))

def originalID (e : Fin p) : AugID l r p := e.castAdd (l+(r+p))

def augLeft : AugID l r p→Fin (l+1) :=
  Fin.addCases (fun e => (G.left e).castSucc)
    (Fin.addCases
      (fun a => if B.lowLeft a<B.highLeft a then a.castSucc else Fin.last l)
      (Fin.addCases (fun _ : Fin r => Fin.last l) (fun _ : Fin p => Fin.last l)))

def augRight : AugID l r p→Fin (r+1) :=
  Fin.addCases (fun e => (G.right e).castSucc)
    (Fin.addCases (fun _ : Fin l => Fin.last r)
      (Fin.addCases
        (fun b => if B.lowRight b<B.highRight b then b.castSucc else Fin.last r)
        (fun _ : Fin p => Fin.last r)))

def augWeight : AugID l r p→Nat :=
  Fin.addCases w (Fin.addCases B.excessLeft (Fin.addCases B.excessRight w))

def aug : BipartiteCopies (l+1) (r+1) (p+(l+(r+p))) := ⟨B.augLeft,B.augRight⟩

def leftUpper : Fin (l+1)→Nat := Fin.lastCases (Series B.highRight) B.highLeft
def rightUpper : Fin (r+1)→Nat := Fin.lastCases (Series B.highLeft) B.highRight

theorem augCap (e : AugID l r p) : B.augWeight e≤D := by
  unfold augWeight
  refine Fin.addCases (fun e => ?_) (fun e => ?_) e
  · simpa using B.limited e
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) e
    · simpa only [Fin.addCases_right,Fin.addCases_left] using B.excess_left_cap a
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) a
      · simpa only [Fin.addCases_right,Fin.addCases_left] using B.excess_right_cap b
      · simpa only [Fin.addCases_right] using B.limited a

end RoundBox
end BipartiteCopies
end BHPT.SmallCore
