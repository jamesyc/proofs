module
public import BHPT.SmallCoreRolePairs

@[expose] public section

/-! The two deterministic rounding operations are applied to one
original list of unordered block pairs and to their real complementary
normalized shares. Every physical pair has one decision. -/
namespace BHPT.SmallCore.SafePairs
open Pairs
variable {l p : Nat}

/-- The low share is the sole datum; the high share is its exact complement. -/
structure Shares (l p : Nat) where
  pairs : Pairs l p
  low : Fin p→Rat
  nonneg : ∀ e,0≤low e
  atMostOne : ∀ e,low e≤1

namespace Shares
variable (S : Shares l p)

def high (e : Fin p) : Rat := 1-S.low e

theorem high_nonneg (e : Fin p) : 0≤S.high e := by
  have h := S.atMostOne e
  unfold high
  grind

theorem high_atMostOne (e : Fin p) : S.high e≤1 := by
  have h := S.nonneg e
  unfold high
  grind

def small (e : Fin p) : Bool := decide ((12:Rat)/25≤S.low e ∧ S.low e≤(13:Rat)/25)

theorem small_iff (e : Fin p) :
    S.small e=true ↔ (12:Rat)/25≤S.low e ∧ S.low e≤(13:Rat)/25 := by
  simp [small]

def lowSmaller (e : Fin p) : Bool := decide (S.low e≤S.high e)

theorem smaller_lo (e : Fin p) : S.lowSmaller e=true ↔ S.low e≤S.high e := by
  simp [lowSmaller]

theorem smaller_hi (e : Fin p) : S.lowSmaller e=false ↔ S.high e<S.low e := by
  simp [lowSmaller,Rat.not_le]

theorem nonSmall_smaller (e : Fin p) (off : S.small e=false) :
    (S.lowSmaller e=true → S.low e≤(12:Rat)/25) ∧
    (S.lowSmaller e=false → S.high e≤(12:Rat)/25) := by
  have obs : ¬ ((12:Rat)/25≤S.low e ∧ S.low e≤(13:Rat)/25) := by
    intro r
    have yes := (S.small_iff e).mpr r
    rw [off] at yes
    contradiction
  constructor
  · intro lo
    have z := (S.smaller_lo e).mp lo
    unfold high at z
    by_cases h : S.low e≤(12:Rat)/25
    · exact h
    · exact False.elim (obs ⟨by grind, by grind⟩)
  · intro hi
    have z := (S.smaller_hi e).mp hi
    unfold high at z ⊢
    by_cases h : 1-S.low e≤(12:Rat)/25
    · exact h
    · exact False.elim (obs ⟨by grind, by grind⟩)

def lowBucket (e : Fin p) : Fin 1001 := shareBucket (S.low e) (S.nonneg e) (S.atMostOne e)
def highBucket (e : Fin p) : Fin 1001 :=
  shareBucket (S.high e) (S.high_nonneg e) (S.high_atMostOne e)

def scheme : RoleScheme l p where
  active := fun e => !(S.small e)
  leftBlock := fun e => if S.lowSmaller e then S.pairs.lo e else S.pairs.hi e
  rightBlock := fun e => if S.lowSmaller e then S.pairs.hi e else S.pairs.lo e
  leftBucket := fun e => if S.lowSmaller e then S.lowBucket e else S.highBucket e
  rightBucket := fun e => if S.lowSmaller e then S.highBucket e else S.lowBucket e

structure Choice where
  half : S.pairs.SmallSelection S.small
  roles : S.scheme.Selection

theorem choose : Nonempty S.Choice := by
  obtain ⟨half⟩ := S.pairs.choose_small S.small
  obtain ⟨roles⟩ := S.scheme.choose
  exact ⟨⟨half,roles⟩⟩

namespace Choice
variable {S : Shares l p} (C : S.Choice)

def safe (e : Fin p) : Prop := S.small e=true ∨ e∈C.roles.K
instance (e : Fin p) : Decidable (C.safe e) := by unfold safe; infer_instance

def firstLow (e : Fin p) : Bool :=
  if S.small e then Pairs.lowFirst C.half.K e
  else if e∈C.roles.K then S.lowSmaller e else !S.lowSmaller e

def lowFinal (e : Fin p) : Rat :=
  if S.small e then
    if C.firstLow e then S.low e-(1:Rat)/25 else S.low e+(1:Rat)/25
  else S.low e

def highFinal (e : Fin p) : Rat := 1-C.lowFinal e

def firstFinal (e : Fin p) : Rat := if C.firstLow e then C.lowFinal e else C.highFinal e

theorem complementary (e : Fin p) : C.lowFinal e+C.highFinal e=1 := by
  unfold highFinal
  grind

theorem only_nonSmall_selected (e : Fin p) (mem : e∈C.roles.K) : S.small e=false := by
  have on := C.roles.onlyActive e mem
  simpa [scheme] using on

theorem safe_first (e : Fin p) (ok : C.safe e) : C.firstFinal e≤(12:Rat)/25 := by
  rcases ok with sm | large
  · have r := (S.small_iff e).mp sm
    unfold firstFinal highFinal lowFinal
    simp only [sm,ite_true]
    by_cases h : C.firstLow e=true <;> simp only [h] <;> grind
  · have o := C.only_nonSmall_selected e large
    have r := S.nonSmall_smaller e o
    unfold firstFinal highFinal lowFinal
    simp only [firstLow,o,Bool.false_eq_true,ite_false,large,ite_true]
    cases h : S.lowSmaller e
    · simpa only [h,Bool.false_eq_true,ite_false,high] using r.2 h
    · simpa only [h,ite_true] using r.1 h

theorem low_drift (e : Fin p) :
    S.low e-(1:Rat)/25≤C.lowFinal e ∧ C.lowFinal e≤S.low e+(1:Rat)/25 := by
  unfold lowFinal
  split
  · split <;> grind
  · grind

theorem high_drift (e : Fin p) :
    S.high e-(1:Rat)/25≤C.highFinal e ∧ C.highFinal e≤S.high e+(1:Rat)/25 := by
  have a := C.low_drift e
  unfold high highFinal
  grind

theorem low_unit (e : Fin p) : 0≤C.lowFinal e ∧ C.lowFinal e≤1 := by
  unfold lowFinal
  split
  · rename_i sm
    have r := (S.small_iff e).mp sm
    split <;> grind
  · exact ⟨S.nonneg e,S.atMostOne e⟩

theorem high_unit (e : Fin p) : 0≤C.highFinal e ∧ C.highFinal e≤1 := by
  have a := C.low_unit e
  unfold highFinal
  grind

end Choice
end Shares
end BHPT.SmallCore.SafePairs
