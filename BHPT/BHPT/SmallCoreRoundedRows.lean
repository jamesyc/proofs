module
public import BHPT.SmallCoreRoundedShares
public import BHPT.SmallCoreSafeRowWeight
public import BHPT.PinProtected

@[expose] public section

/-! Read the half-unit nearest-rounding errors on whole incidence
rows. Include the flow correction budget at every possible incident
pair, not just selected favorable pairs. -/
namespace BHPT.SmallCore.SafePairs.Shares.Choice

variable {l p : Nat} {S : Shares l p} (C : S.Choice)

def incRounded (b : Nat) (a : Fin (p+p)) : Nat :=
  Fin.addCases (C.lowRound b) (C.highRound b) a

theorem inc_round_errors (b : Nat) (a : Fin (p+p)) :
    (b:Rat)*C.incFinal a-(1:Rat)/2≤(C.incRounded b a:Rat) ∧
      (C.incRounded b a:Rat)≤(b:Rat)*C.incFinal a+(1:Rat)/2 := by
  revert a
  refine Fin.addCases ?_ ?_
  · intro e
    simpa only [incFinal,incRounded,Fin.addCases_left] using (C.rounded_end_errors b e).1
  · intro e
    simpa only [incFinal,incRounded,Fin.addCases_right] using (C.rounded_end_errors b e).2

private theorem cast_row {α : Type} (A : List α) (f : α→Nat) :
    (mass A f:Rat)=rowMass A (fun a => (f a:Rat)) := by
  unfold mass rowMass
  rw [AtomPrep.PinColor.cast_sum_nat,List.map_map]
  rfl

theorem whole_round_error (b : Nat) (A : List (Fin (p+p))) :
    (b:Rat)*rowMass A C.incFinal-(A.length:Rat)/2≤(mass A (C.incRounded b):Rat) ∧
      (mass A (C.incRounded b):Rat)≤(b:Rat)*rowMass A C.incFinal+(A.length:Rat)/2 := by
  have low := rowMass_le A (fun a => (b:Rat)*C.incFinal a+(-(1:Rat)/2))
    (fun a => (C.incRounded b a:Rat)) (fun a _ => by
      have h := (C.inc_round_errors b a).1
      grind)
  have top := rowMass_le A (fun a => (C.incRounded b a:Rat))
    (fun a => (b:Rat)*C.incFinal a+(1:Rat)/2) (fun a _ => (C.inc_round_errors b a).2)
  rw [rowMass_add,rowMass_scale,rowMass_const,←cast_row] at low
  rw [rowMass_add,rowMass_scale,rowMass_const,←cast_row] at top
  exact ⟨by grind,by grind⟩

/-- All rounded second shares augmented by arbitrary allowable
integer pair corrections fit one explicit donor-reserve bill. -/
theorem corrected_second_ceiling (b u : Nat) (w : Fin (p+p)→Nat)
    (cap : ∀ a,(w a:Rat)≤(C.incRounded b a:Rat)+(u:Rat)) (x : Fin l) :
    (mass ((S.row x).filter C.second) w:Rat)≤
      (b:Rat)*((14:Rat)/25*rowMass (S.row x) S.incBase+
      (2002+(168:Rat)/625)+(1:Rat)/1000*((S.row x).length:Rat))+
      ((u:Rat)+(1:Rat)/2)*((S.row x).length:Rat) := by
  let A := (S.row x).filter C.second
  have rounding := (C.whole_round_error b A).2
  have integral := rowMass_le A _ _ (fun a _ => cap a)
  rw [rowMass_add,rowMass_const,←cast_row,←cast_row] at integral
  have sizes := Rat.natCast_le_natCast.mpr (List.length_filter_le C.second (S.row x))
  have cost := Rat.mul_le_mul_of_nonneg_left sizes
    (show 0≤(u:Rat)+(1:Rat)/2 from Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel))
  have base := Rat.mul_le_mul_of_nonneg_left (C.second_weight x) (Rat.natCast_nonneg (a:=b))
  change (b:Rat)*rowMass A C.incFinal≤_ at base
  change (A.length:Rat)≤((S.row x).length:Rat) at sizes
  change ((u:Rat)+(1:Rat)/2)*(A.length:Rat)≤_ at cost
  change (mass A w:Rat)≤_
  grind

end BHPT.SmallCore.SafePairs.Shares.Choice
