module
public import BHPT.PathPScalarTerminal
public import BHPT.PathCFourthDraw

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel CPrecharge PinMerge TerminalMoments
variable {c d k b n m t : Nat} (U : Orders c d k)

def Orders.p2LiteralCutoff : Nat :=
  U.p2Cutoff 1 0+cFourthDrawCut 41 U.rawCTick+fourthSpreadCut 16 3

def Orders.cLiteralError (b : Nat) := U.rawCTick*((2*b:Nat):Rat)

theorem Orders.p2_literal_window (big : U.p2LiteralCutoff≤b) (r : Nat)
    (cap : r≤fourthUp (hostOrder b)+11) :
    ∃ z0 : 0<U.cLiteralError b,
      U.cLiteralError b≤U.rawCTick*(hostOrder b:Rat) ∧
      (let D := (dyadicScale (2*b) 41 (U.cLiteralError b) z0).scale*((2*max 1 r:Nat):Rat)
       D≤1/2 ∧ 2*D*D*((2*b:Nat):Rat)≤1/2) ∧
      ((r+1)*sampleScale (hostOrder b)≤hostOrder b ∧ r*(hostOrder b).log2^3≤hostOrder b) ∧
      U.P2Bounds b 1 0 := by
  have G := U.p2Cutoff_valid (b:=b) (C:=1) (j:=0)
    (Nat.le_trans (show U.p2Cutoff 1 0≤U.p2LiteralCutoff by unfold Orders.p2LiteralCutoff;omega) big)
  have C := Nat.le_trans (show cFourthDrawCut 41 U.rawCTick≤U.p2LiteralCutoff by
    unfold Orders.p2LiteralCutoff;omega) big
  have E := Nat.le_trans (show fourthSpreadCut 16 3≤U.p2LiteralCutoff by
    unfold Orders.p2LiteralCutoff;omega) big
  have b0 : 0<b := (U.armNominal G.order).bn
  have v0 : 0<2*b := by omega
  have vN : hostOrder b≤2*(2*b) := by unfold hostOrder;omega
  have cB : cFourthDrawCut 41 U.rawCTick≤2*b := by omega
  have eB : fourthSpreadCut 16 3≤hostOrder b := by unfold hostOrder;omega
  have e16 : 16≤hostOrder b := by
    have w := G.eHost.size
    have v := U.positive.2.1
    have ww := U.positive.2.2.1
    have e := Nat.mul_pos v ww
    omega
  have z0 : 0<U.cLiteralError b := Rat.mul_pos U.rawCTick_pos (Rat.natCast_pos.mpr v0)
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
    (show 2*b≤hostOrder b by unfold hostOrder;omega)) (Rat.le_of_lt U.rawCTick_pos)
  refine ⟨z0,z,?_,fourth_spread_room e16 eB (by omega) cap,G⟩
  exact c_pair_draw_fourth (K:=41) U.rawCTick_pos v0 cB vN cap

end BHPT.PathCase.StageG
