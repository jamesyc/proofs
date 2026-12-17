module
public import BHPT.PathPScalarTapes

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel
variable {c d k b n m t : Nat} (U : Orders c d k)

def p2EScale (large : U.threshold≤b) (scatter : Nat) :
    EScale b (U.middle b) (U.pending b) n m t :=
  U.eFixed large (U.sevenFree b) (U.p2ETicks b) (U.canonicalGuest b) scatter

theorem cTick_members {x : Rat} (h : x∈U.rawCRates) : U.rawCTick≤x := price_meet_le _ h
theorem graphTick_members {x : Rat} (h : x∈U.finishGraphRates) : U.finishGraphTick≤x := price_meet_le _ h
theorem dEdge_members {x : Rat} (h : x∈U.dEdgeRates) : U.dEdgeTick≤x := price_meet_le _ h
theorem dCard_members {x : Rat} (h : x∈U.dCardRates) : U.dCardTick≤x := price_meet_le _ h
theorem oldE_members {x : Rat} (h : x∈U.oldERates) : U.oldETick≤x := price_meet_le _ h

theorem p2Error_subordination :
    40*U.rawCTick≤U.fTick ∧
    2800*U.rawCTick≤U.oldETick ∧
    200*U.rawCTick≤U.eShapeTick ∧
    360*U.rawCTick≤U.finishGraphTick ∧
    4800*U.rawCTick≤U.dBumpTick U.dEdgeTick ∧
    120*U.rawCTick≤U.finishTick := by
  have f := Rat.mul_le_mul_of_nonneg_right (U.cTick_members (x:=U.fTick/40) (by simp [rawCRates]))
    (by decide +kernel : (0:Rat)≤40)
  have o := Rat.mul_le_mul_of_nonneg_right (U.cTick_members (x:=U.oldETick/2800) (by simp [rawCRates]))
    (by decide +kernel : (0:Rat)≤2800)
  have e := Rat.mul_le_mul_of_nonneg_right (U.cTick_members (x:=U.eShapeTick/200) (by simp [rawCRates]))
    (by decide +kernel : (0:Rat)≤200)
  have g := Rat.mul_le_mul_of_nonneg_right (U.cTick_members (x:=U.finishGraphTick/360) (by simp [rawCRates]))
    (by decide +kernel : (0:Rat)≤360)
  have j := Rat.mul_le_mul_of_nonneg_right (U.cTick_members (x:=U.dBumpTick U.dEdgeTick/4800) (by simp [rawCRates]))
    (by decide +kernel : (0:Rat)≤4800)
  rw [Rat.div_mul_cancel (by decide)] at f o e g j
  have high := U.oldE_members (x:=U.finishTick/3) (by simp [oldERates])
  have a := Rat.le_trans o high
  have k := Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (120:Rat)≤2800) (Rat.le_of_lt U.rawCTick_pos)
  have b := Rat.le_trans k (by simpa only [Rat.mul_comm] using a : 2800*U.rawCTick≤U.finishTick/3)
  have t : U.finishTick/3≤U.finishTick := by
    have z := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (3:Rat)⁻¹≤1)
      (Rat.le_of_lt U.finishTick_positive)
    simpa only [Rat.div_def, Rat.mul_one] using z
  exact ⟨by simpa only [Rat.mul_comm] using f,by simpa only [Rat.mul_comm] using o,
    by simpa only [Rat.mul_comm] using e,by simpa only [Rat.mul_comm] using g,
    by simpa only [Rat.mul_comm] using j,Rat.le_trans b t⟩

theorem p2_e_forecasts (large : U.threshold≤b) (scatter : Nat)
    (largeD : 16*U.w≤hostOrder b)
    (rounding : 8*U.finishInv≤hostOrder b) :
    let N := (hostOrder b:Rat)
    let E := 40*U.rawCTick*N
    let s := U.p2EScale (n:=n) (m:=m) (t:=t) large scatter
    ESizeSlack s E ∧
    s.Accuracy (U.errors b) (U.finishTick*N) (tolerance b U.K) ∧
    LongSlack b (U.long b) U.h U.l U.freeFloor (U.physicalDensity b) s.α s.τ s.Δ s.ΔD (70*E) := by
  intro N E s
  obtain ⟨f,o,e,g,j,t'⟩ := U.p2Error_subordination
  have n0 : 0≤N := Rat.natCast_nonneg
  have c0 := Rat.le_of_lt U.rawCTick_pos
  have ef := Rat.mul_le_mul_of_nonneg_right f n0
  have ee := Rat.mul_le_mul_of_nonneg_right e n0
  have et := Rat.mul_le_mul_of_nonneg_right t' n0
  have r : 0≤U.finishTick*N := Rat.mul_nonneg (Rat.le_of_lt U.finishTick_positive) n0
  have graph := Rat.mul_le_mul_of_nonneg_right
    (U.graphTick_members (x:=U.finishTick) (by simp [finishGraphRates])) n0
  have ea : U.eCardTick≤U.finishTick ∧ U.eCardTick≤(U.h:Rat)⁻¹ := by
    unfold eCardTick
    rw [Rat.min_def]
    split <;> constructor <;> grind only
  have ε : s.ε≤U.finishTick*((b:Rat)*N) := by
    change 3*E*(b:Rat)≤_
    have z := Rat.mul_le_mul_of_nonneg_right et (Rat.natCast_nonneg (a:=b))
    unfold E
    grind only
  have star : s.jerr≤U.finishTick*N := by change 3*E≤_; unfold E;grind only
  have es : ESizeSlack s E := by
    refine ⟨?_,?_,?_,Rat.le_refl,(by change (b:Rat)*(3*E)≤3*E*(b:Rat); rw [Rat.mul_comm (b:Rat) (3*E)];exact Rat.le_refl),Rat.le_refl⟩
    · change 2*E≤U.eShapeTick*N
      have q := Rat.mul_nonneg c0 n0
      unfold E;grind only
    all_goals
      change 5*E≤U.eShapeTick*N
      unfold E;grind only
  have er : s.Accuracy (U.errors b) (U.finishTick*N) (tolerance b U.K) :=
    U.e_accuracy_by_clock large s rounding r Rat.le_refl Rat.le_refl graph ε star ea.1
  have E16 := U.dEdge_members (x:=1/16) (by simp [dEdgeRates])
  have EG := U.dEdge_members (x:=12/((U.v:Rat)*(U.w:Rat))) (by simp [dEdgeRates])
  have α := (U.priced_edge_band large largeD (Rat.le_of_lt U.dEdgeTick_pos) E16 EG).1
  have long := U.longSlack_by_clock large α.1 α.2 ef
    (U.dCard_members (x:=U.fEdgeTick) (by simp [dCardRates])) ea.2
  exact ⟨es,er,long⟩

end BHPT.PathCase.StageG.Orders
