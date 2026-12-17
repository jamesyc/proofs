module
public import BHPT.PathChestPressureCenter

@[expose] public section

/-! P Stage E, before the side draw. Each observable on the fixed graph
uses the real endpoint addresses and the guest's actual free mask.
In particular the two neighbour corrections have their signs already
at this level; only their sum will be sampled. -/

namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip

/-- The data for one **oriented** physical edge x→y on a bare request.
Nothing here depends on the assigned side word. -/
structure RoleFrame where
  first : Bool
  second : Bool
  fromOld : Prop
  intoOld : Prop
  bothFree : Prop
  firstHit : Prop
  secondHit : Prop

namespace RoleFrame

def one (a b : Bool) : Rat := indicator (a==b)
def two (a b x y : Bool) : Rat := indicator ((a==x) && (b==y))

def insideFive (a b : Bool) (W : SevenWord) : Rat :=
  two a b W.a1 W.a2 + two a b W.a2 W.a3 + two a b W.a3 W.a4 +
  two a b W.a4 W.a5 + two a b W.a5 W.a6

variable (R : RoleFrame)
noncomputable def pins (W : SevenWord) : Rat :=
  tally R.fromOld * one R.second W.a1 + tally R.intoOld * one R.first W.a6

noncomputable def core (W : SevenWord) : Rat :=
  tally R.bothFree * insideFive R.first R.second W

noncomputable def adjError (d : Rat) (hit : Prop) : Rat :=
  tally (R.bothFree ∧ hit) - d * tally R.bothFree

noncomputable def drift (d : Rat) (W : SevenWord) : Rat :=
  R.adjError d R.firstHit * two R.first R.second W.a1 W.a2 +
  R.adjError d R.secondHit * two R.first R.second W.a5 W.a6

theorem pins_flip (W : SevenWord) : R.pins W.flip=R.pins W := rfl
theorem drift_flip (d : Rat) (W : SevenWord) : R.drift d W.flip=R.drift d W := rfl

theorem one_range (a b : Bool) : 0≤one a b ∧ one a b≤1 := by
  cases a <;> cases b <;> decide

theorem two_range (a b x y : Bool) : 0≤two a b x y ∧ two a b x y≤1 := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem tally_range (p : Prop) : 0≤tally p ∧ tally p≤1 := by
  unfold tally; split <;> decide

private theorem unit_mul {a b : Rat} (p : 0≤a ∧ a≤1) (q : 0≤b ∧ b≤1) :
    0≤a*b ∧ a*b≤1 := by
  exact ⟨Rat.mul_nonneg p.1 q.1,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right p.2 q.1)
    (by rw [Rat.one_mul]; exact q.2)⟩

theorem pins_range (W : SevenWord) : 0≤R.pins W ∧ R.pins W≤2 := by
  have u := unit_mul (tally_range R.fromOld) (one_range R.second W.a1)
  have v := unit_mul (tally_range R.intoOld) (one_range R.first W.a6)
  unfold pins
  grind only

theorem core_range (W : SevenWord) : 0≤R.core W ∧ R.core W≤5 := by
  have u := two_range R.first R.second W.a1 W.a2
  have v := two_range R.first R.second W.a2 W.a3
  have w := two_range R.first R.second W.a3 W.a4
  have z := two_range R.first R.second W.a4 W.a5
  have h := two_range R.first R.second W.a5 W.a6
  unfold core tally insideFive
  split <;> grind only

theorem drift_range {d : Rat} (h : 0≤d ∧ d≤1) (W : SevenWord) :
    -2≤R.drift d W ∧ R.drift d W≤2 := by
  have k (p : Prop) (a b : Bool) :
      -1≤R.adjError d p * two R.first R.second a b ∧
        R.adjError d p * two R.first R.second a b≤1 := by
    have pos := unit_mul (tally_range (R.bothFree ∧ p)) (two_range R.first R.second a b)
    have neg := unit_mul (unit_mul h (tally_range R.bothFree)) (two_range R.first R.second a b)
    unfold adjError
    grind only
  have l := k R.firstHit W.a1 W.a2
  have r := k R.secondHit W.a5 W.a6
  unfold drift
  grind only

end RoleFrame

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

def frameAt (a : Fin t) (x y : Fin (hostOrder b)) : RoleFrame :=
  let f := E.free (E.origin a).1
  ⟨E.side x,E.side y,x=E.start a ∧ f y=true, f x=true ∧ y=E.stop a,
   f x=true ∧ f y=true,G.Adj x (E.start a),G.Adj y (E.stop a)⟩

def wholeAt (e : Edge (hostOrder b)) (f : RoleFrame → SevenWord → Rat)
    (a : Fin t) (W : SevenWord) : Rat :=
  f (frameAt E a e.low e.high) W + f (frameAt E a e.high e.low) W

end BHPT.PathCase.StageG
