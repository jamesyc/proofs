module
public import BHPT.PathDPriceClock
public import BHPT.PathEAccuracyClock
public import BHPT.PathERateClock

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame TerminalMoments
variable {c d k b : Nat} (U : Orders c d k)

def ePoolTick := min U.reserveMinimum U.finishTick/1440
def eShapeList : List Rat :=
  [1/64,U.shortPinFloor/2,U.shortCoreFloor/15,
   U.reserveMinimum/(40*(1+U.eNoiseMultiplier)),
   U.finishTick/(8*(1+U.eNoiseMultiplier)),
   1/(8*(6*U.poolLin+U.poolEdgeLin))]
def eShapeTick := priceMeet 1 U.eShapeList
def eClipTick := U.eShapeTick/2

theorem ePoolTick_pos : 0<U.ePoolTick := by
  unfold ePoolTick
  have h := U.reserveMinimum_pos
  have t := U.finishTick_positive
  apply Rat.mul_pos _ (by decide +kernel)
  rw [Rat.min_def]; split <;> assumption

theorem eShapeTick_pos : 0<U.eShapeTick := by
  have V := U.d_units_pos
  have N0 : 0≤U.eNoiseMultiplier := by
    unfold eNoiseMultiplier
    exact Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt V.2.2.2.2.2))
      (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg
        (Rat.le_of_lt V.2.2.2.2.2) (Rat.le_of_lt V.2.2.2.2.2)))
  have I : 0<U.shortSupportInv := Rat.mul_pos (by decide +kernel)
    (Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.1))
  have B : 0<2*(U.u:Rat) := Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1)
  have L : 0<U.poolLin := Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1)
  have K : 0<6*U.poolLin+U.poolEdgeLin := by
    have p := Rat.mul_pos (by decide +kernel : (0:Rat)<6) L
    have h := V.2.2.2.2.2
    grind only
  have O : 0<1+U.eNoiseMultiplier := by grind only
  unfold eShapeTick
  apply price_meet_pos (by decide +kernel)
  intro r m
  simp only [eShapeList,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · exact Rat.mul_pos (Rat.inv_pos.mpr (Rat.mul_pos I B)) (by decide +kernel)
  · exact Rat.mul_pos (Rat.inv_pos.mpr (Rat.mul_pos I (Rat.mul_pos B B))) (by decide +kernel)
  · exact Rat.mul_pos U.reserveMinimum_pos (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) O))
  · exact Rat.mul_pos U.finishTick_positive (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) O))
  · exact Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) K))

theorem eWindowPrices :
    U.ePoolTick≤1/36 ∧ U.eShapeTick≤1/64 ∧ 0<U.eClipTick ∧ U.eClipTick≤U.eShapeTick ∧ U.eClipTick≤1/40 ∧
    2*U.eShapeTick≤U.shortPinFloor ∧ 15*U.eShapeTick≤U.shortCoreFloor ∧
    U.eNoiseMultiplier*U.eShapeTick+36*U.ePoolTick≤U.reserveMinimum/10 ∧
    2*(U.eNoiseMultiplier*U.eShapeTick)+54*U.ePoolTick≤U.finishTick ∧
    U.eShapeTick*(6*U.poolLin+U.poolEdgeLin)≤1/8 := by
  let ε := U.eShapeTick
  let p := U.ePoolTick
  let C := U.eNoiseMultiplier
  let A := U.poolEdgeLin
  let K := 6*U.poolLin+A
  let f := U.finishTick
  let τ := U.reserveMinimum
  have V := U.d_units_pos
  have C0 : 0≤C := Rat.add_nonneg
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt V.2.2.2.2.2))
    (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg
      (Rat.le_of_lt V.2.2.2.2.2) (Rat.le_of_lt V.2.2.2.2.2)))
  have K0 : 0<K := by
    have u := Rat.natCast_pos.mpr U.positive.1
    have z := Rat.mul_pos (by decide +kernel : (0:Rat)<12) u
    change 0<U.poolLin at z
    have q := Rat.mul_pos (by decide +kernel : (0:Rat)<6) z
    unfold K A
    have j := V.2.2.2.2.2
    grind only
  have pos := U.eShapeTick_pos
  have τ0 := U.reserveMinimum_pos
  have f0 := U.finishTick_positive
  have q : 0<1+C := by grind only
  have pτ : p≤τ/1440 := by
    unfold p ePoolTick
    apply Rat.mul_le_mul_of_nonneg_right _ (by decide +kernel : (0:Rat)≤(1440:Rat)⁻¹)
    rw [Rat.min_def]; split <;> grind only
  have pf : p≤f/1440 := by
    unfold p ePoolTick
    apply Rat.mul_le_mul_of_nonneg_right _ (by decide +kernel : (0:Rat)≤(1440:Rat)⁻¹)
    rw [Rat.min_def]; split <;> grind only
  have f1 : f≤1 := by
    let T := (U.finishInv:Rat)
    have t : 1≤T := Rat.natCast_le_natCast.mpr (show 1≤U.finishInv from by unfold finishInv;omega)
    have t0 : 0<T := Rat.natCast_pos.mpr (by unfold finishInv;omega)
    apply Rat.le_of_mul_le_mul_right _ t0
    change T⁻¹*T≤1*T
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt t0),Rat.one_mul]
    exact t
  have cap : ∀ r∈U.eShapeList, ε≤r := fun _ h=>price_meet_le _ h
  have ε1 := cap (1/64) (by simp [eShapeList])
  have eP := Rat.mul_le_mul_of_nonneg_right (cap _ (by simp [eShapeList] :
    U.shortPinFloor/2∈U.eShapeList)) (by decide +kernel : (0:Rat)≤2)
  rw [Rat.div_mul_cancel (by decide)] at eP
  have eC := Rat.mul_le_mul_of_nonneg_right (cap _ (by simp [eShapeList] :
    U.shortCoreFloor/15∈U.eShapeList)) (by decide +kernel : (0:Rat)≤15)
  rw [Rat.div_mul_cancel (by decide)] at eC
  have eT := Rat.mul_le_mul_of_nonneg_right (cap _ (by simp [eShapeList,C,τ] :
    τ/(40*(1+C))∈U.eShapeList)) (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤40) (Rat.le_of_lt q))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) q))] at eT
  have eF := Rat.mul_le_mul_of_nonneg_right (cap _ (by simp [eShapeList,C,f] :
    f/(8*(1+C))∈U.eShapeList)) (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤8) (Rat.le_of_lt q))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) q))] at eF
  have eK := Rat.mul_le_mul_of_nonneg_right (cap _ (by simp [eShapeList,K,A] :
    1/(8*K)∈U.eShapeList)) (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤8) (Rat.le_of_lt K0))
  rw [Rat.div_mul_cancel (by exact Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) K0))] at eK
  have Cε := Rat.mul_nonneg C0 (Rat.le_of_lt pos)
  have clip0 : 0<U.eClipTick := Rat.mul_pos pos (by decide +kernel)
  change p≤1/36 ∧ ε≤1/64 ∧ 0<U.eClipTick ∧ U.eClipTick≤ε ∧ U.eClipTick≤1/40 ∧
    2*ε≤U.shortPinFloor ∧ 15*ε≤U.shortCoreFloor ∧ C*ε+36*p≤τ/10 ∧
    2*(C*ε)+54*p≤f ∧ ε*K≤1/8
  change 0<ε at pos
  change ε≤1/64 at ε1
  have clip : U.eClipTick=ε/2 := rfl
  refine ⟨?_,ε1,clip0,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [clip,Rat.div_def] at * <;> grind only

end BHPT.PathCase.StageG.Orders
