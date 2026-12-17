module
public import BHPT.SmallCoreFlowRejoin
public import BHPT.SmallCoreSafePairPlan

@[expose] public section

/-! Round the actual second share on each original pair to its nearest
integer, give the first side the exact complement, and preserve the
half-unit bound for both orientations. -/
namespace BHPT.SmallCore.SafePairs.Shares.Choice

variable {l p : Nat} {S : Shares l p} (C : S.Choice)

def nearest (x : Rat) : Nat := (x+(1:Rat)/2).floor.toNat

theorem nearest_bounds (x : Rat) (lo : 0≤x) :
    x-(1:Rat)/2<(nearest x:Rat) ∧ (nearest x:Rat)≤x+(1:Rat)/2 := by
  have floorLo : 0≤(x+(1:Rat)/2).floor := Rat.le_floor_iff.mpr (by push_cast; grind)
  have cast : (nearest x:Int)=(x+(1:Rat)/2).floor := Int.toNat_of_nonneg floorLo
  have eq : (nearest x:Rat)=((x+(1:Rat)/2).floor:Rat) := by
    rw [←cast,Rat.intCast_natCast]
  constructor
  · rw [eq]
    have low := Rat.lt_floor_add_one (x+(1:Rat)/2)
    rw [Rat.intCast_add,Rat.intCast_one] at low
    grind
  · rw [eq]
    exact Rat.floor_le _

theorem nearest_cap (b : Nat) (x : Rat) (lo : 0≤x) (hi : x≤(b:Rat)) : nearest x≤b := by
  have h := (nearest_bounds x lo).2
  by_cases big : b<nearest x
  · have k := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt big)
    push_cast at k
    exact False.elim (by grind)
  · exact Nat.le_of_not_gt big

def secondFinal (e : Fin p) : Rat := if C.firstLow e then C.highFinal e else C.lowFinal e

theorem second_unit (e : Fin p) : 0≤C.secondFinal e ∧ C.secondFinal e≤1 := by
  unfold secondFinal
  split
  · exact C.high_unit e
  · exact C.low_unit e

theorem final_pair (e : Fin p) : C.firstFinal e+C.secondFinal e=1 := by
  have comp := C.complementary e
  unfold firstFinal secondFinal
  split <;> simp_all [Rat.add_comm]

def secondRound (b : Nat) (e : Fin p) : Nat := nearest ((b:Rat)*C.secondFinal e)

theorem secondRound_cap (b : Nat) (e : Fin p) : C.secondRound b e≤b := by
  obtain ⟨lo,hi⟩ := C.second_unit e
  have cap := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a:=b))
  rw [Rat.mul_one] at cap
  exact nearest_cap b _ (Rat.mul_nonneg Rat.natCast_nonneg lo) cap

def firstRound (b : Nat) (e : Fin p) : Nat := b-C.secondRound b e

theorem round_sum (b : Nat) (e : Fin p) : C.firstRound b e+C.secondRound b e=b :=
  Nat.sub_add_cancel (C.secondRound_cap b e)

theorem round_error (b : Nat) (e : Fin p) :
    ((b:Rat)*C.firstFinal e-(1:Rat)/2≤(C.firstRound b e:Rat) ∧
      (C.firstRound b e:Rat)≤(b:Rat)*C.firstFinal e+(1:Rat)/2) ∧
    ((b:Rat)*C.secondFinal e-(1:Rat)/2≤(C.secondRound b e:Rat) ∧
      (C.secondRound b e:Rat)≤(b:Rat)*C.secondFinal e+(1:Rat)/2) := by
  have r := nearest_bounds ((b:Rat)*C.secondFinal e)
    (Rat.mul_nonneg Rat.natCast_nonneg (C.second_unit e).1)
  change (b:Rat)*C.secondFinal e-(1:Rat)/2<(C.secondRound b e:Rat) ∧
    (C.secondRound b e:Rat)≤(b:Rat)*C.secondFinal e+(1:Rat)/2 at r
  have s := congrArg (fun x : Rat => (b:Rat)*x) (C.final_pair e)
  rw [Rat.mul_add,Rat.mul_one] at s
  have eq := congrArg (fun t : Nat => (t:Rat)) (C.round_sum b e)
  rw [Rat.natCast_add] at eq
  exact ⟨⟨by grind,by grind⟩,⟨Rat.le_of_lt r.1,r.2⟩⟩

def lowRound (b : Nat) (e : Fin p) : Nat :=
  if C.firstLow e then C.firstRound b e else C.secondRound b e

def highRound (b : Nat) (e : Fin p) : Nat :=
  if C.firstLow e then C.secondRound b e else C.firstRound b e

theorem rounded_complement (b : Nat) (e : Fin p) : C.lowRound b e+C.highRound b e=b := by
  have eq := C.round_sum b e
  unfold lowRound highRound
  split <;> simp_all [Nat.add_comm]

theorem rounded_safe (b : Nat) (e : Fin p) (safe : C.safe e) :
    (C.firstRound b e:Rat)≤(12:Rat)/25*(b:Rat)+(1:Rat)/2 := by
  have h := (C.round_error b e).1.2
  have j := Rat.mul_le_mul_of_nonneg_left (C.safe_first e safe) (Rat.natCast_nonneg (a:=b))
  grind

theorem rounded_end_errors (b : Nat) (e : Fin p) :
    ((b:Rat)*C.lowFinal e-(1:Rat)/2≤(C.lowRound b e:Rat) ∧
      (C.lowRound b e:Rat)≤(b:Rat)*C.lowFinal e+(1:Rat)/2) ∧
    ((b:Rat)*C.highFinal e-(1:Rat)/2≤(C.highRound b e:Rat) ∧
      (C.highRound b e:Rat)≤(b:Rat)*C.highFinal e+(1:Rat)/2) := by
  have h := C.round_error b e
  unfold firstFinal secondFinal at h
  unfold lowRound highRound
  by_cases branch : C.firstLow e=true
  · simpa only [branch,ite_true] using h
  · have test : C.firstLow e=false := Bool.eq_false_iff.mpr branch
    simp only [test,Bool.false_eq_true,ite_false] at h ⊢
    exact ⟨h.2,h.1⟩

end BHPT.SmallCore.SafePairs.Shares.Choice
