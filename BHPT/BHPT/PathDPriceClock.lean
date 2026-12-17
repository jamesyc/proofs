module
public import BHPT.PathDUnitPrices

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine TerminalMoments
def priceMeet (a : Rat) : List Rat→Rat
  | [] => a
  | x::xs => min x (priceMeet a xs)

theorem price_meet_pos {a : Rat} (ha : 0<a) (X : List Rat) (law : ∀ x∈X,0<x) :
    0<priceMeet a X := by
  induction X with
  | nil => exact ha
  | cons x X ih =>
    have p := law x (List.mem_cons_self ..)
    have q := ih (fun y m=>law y (List.mem_cons_of_mem x m))
    rw [priceMeet,Rat.min_def]
    split <;> assumption

theorem price_meet_le {a : Rat} (X : List Rat) {x : Rat} (m : x∈X) :
    priceMeet a X≤x := by
  induction X with
  | nil => simp at m
  | cons y X ih =>
    rw [priceMeet,Rat.min_def]
    have q : x=y∨x∈X := List.mem_cons.mp m
    rcases q with rfl|m
    · split <;> grind only
    · have p := ih m
      split <;> grind only

namespace Orders
variable {c d k b : Nat} (U : Orders c d k)

def dPoolTick (e : Rat) := e/144
def dNoiseInv := 64*U.poolEdgeLin+198*(U.poolEdgeLin*U.poolEdgeLin)
def dBumpList (e : Rat) : List Rat :=
  [U.dAnchorRate/32,U.dMixRate/99,U.dHitRate/27,
    e/(2*U.dNoiseInv),dPoolTick e/(54*U.dPoolInv),
    (8*((U.u:Rat)*(U.u:Rat)))⁻¹]
def dBumpTick (e : Rat) := priceMeet 1 (U.dBumpList e)
def dPriceFloor (e : Rat) := max (Arm.Nominal.drawCutoff (U.dBumpTick e))
  (max (natCeil (16/U.dBumpTick e)) (natCeil (10*U.dPoolInv/dPoolTick e)))

theorem dBump_positive {e : Rat} (e0 : 0<e) : 0<U.dBumpTick e := by
  obtain ⟨v,t,j,d,G,A⟩ := U.d_units_pos
  have h : 0<U.dHitRate := Rat.mul_pos (Rat.mul_pos (by decide +kernel) t) d
  have a : 0<U.dAnchorRate := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide +kernel) v) t) j
  have z : 0<U.dMixRate := Rat.mul_pos h (Rat.mul_pos (Rat.pow_pos v) j)
  have o : 0<U.dNoiseInv := by
    unfold dNoiseInv
    have a := Rat.mul_pos (by decide +kernel : (0:Rat)<64) A
    have b := Rat.mul_pos (by decide +kernel : (0:Rat)<198) (Rat.mul_pos A A)
    grind only
  have p : 0<dPoolTick e := Rat.mul_pos e0 (by decide +kernel)
  have s : 0<(8*((U.u:Rat)*(U.u:Rat)))⁻¹ := Rat.inv_pos.mpr
    (Rat.mul_pos (by decide +kernel) (Rat.mul_pos
      (Rat.natCast_pos.mpr U.positive.1) (Rat.natCast_pos.mpr U.positive.1)))
  unfold dBumpTick
  apply price_meet_pos (by decide +kernel)
  intro x hx
  simp only [dBumpList,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Rat.mul_pos a (by decide +kernel)
  · exact Rat.mul_pos z (by decide +kernel)
  · exact Rat.mul_pos h (by decide +kernel)
  · exact Rat.mul_pos e0 (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) o))
  · exact Rat.mul_pos p (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) G))
  · exact s

theorem d_bump_obligations {e : Rat} (e0 : 0<e)
    (big : U.dPriceFloor e≤b) :
    let μ := U.dBumpTick e
    let pool := dPoolTick e
    (32*μ≤U.dAnchorRate) ∧ (99*μ≤U.dMixRate) ∧ (27*μ≤U.dHitRate) ∧
    (U.dNoiseInv*μ+36*pool≤e) ∧ (27*U.poolEdgeLin*μ+36*pool≤e) ∧
    ((5+27*μ*(b:Rat))*U.dPoolInv≤pool*(b:Rat)) ∧
    (8*μ*((U.u:Rat)*(U.u:Rat))≤1) ∧ (16≤μ*(b:Rat)) ∧ (Arm.Nominal.drawCutoff μ≤b) := by
  let μ := U.dBumpTick e
  let pool := dPoolTick e
  let G := U.dPoolInv
  let A := U.poolEdgeLin
  let R := U.dNoiseInv
  have μ0 := U.dBump_positive e0
  have p0 : 0<pool := Rat.mul_pos e0 (by decide +kernel)
  obtain ⟨_,_,_,_,G0,A0⟩ := U.d_units_pos
  have R0 : 0<R := by
    unfold R dNoiseInv
    have a := Rat.mul_pos (by decide +kernel : (0:Rat)<64) A0
    have b := Rat.mul_pos (by decide +kernel : (0:Rat)<198) (Rat.mul_pos A0 A0)
    grind only
  have bound : ∀ x∈U.dBumpList e, μ≤x := fun _ h=>price_meet_le _ h
  have v := Rat.mul_le_mul_of_nonneg_right (bound _ (by simp [dBumpList] :
    U.dAnchorRate/32∈U.dBumpList e)) (by decide +kernel : (0:Rat)≤32)
  have m := Rat.mul_le_mul_of_nonneg_right (bound _ (by simp [dBumpList] :
    U.dMixRate/99∈U.dBumpList e)) (by decide +kernel : (0:Rat)≤99)
  have h := Rat.mul_le_mul_of_nonneg_right (bound _ (by simp [dBumpList] :
    U.dHitRate/27∈U.dBumpList e)) (by decide +kernel : (0:Rat)≤27)
  rw [Rat.div_mul_cancel (by decide)] at v m h
  have er := Rat.mul_le_mul_of_nonneg_right (bound _ (by simp [dBumpList,R] :
    e/(2*R)∈U.dBumpList e)) (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.le_of_lt R0))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) R0))] at er
  have po := Rat.mul_le_mul_of_nonneg_right (bound _ (by simp [dBumpList,pool,G] :
    pool/(54*G)∈U.dBumpList e)) (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤54) (Rat.le_of_lt G0))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) G0))] at po
  have den : 0<8*((U.u:Rat)*(U.u:Rat)) := Rat.mul_pos (by decide +kernel) (Rat.mul_pos
    (Rat.natCast_pos.mpr U.positive.1) (Rat.natCast_pos.mpr U.positive.1))
  have du := Rat.mul_le_mul_of_nonneg_right (bound _ (by simp [dBumpList] :
    (8*((U.u:Rat)*(U.u:Rat)))⁻¹∈U.dBumpList e)) (Rat.le_of_lt den)
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt den)] at du
  have b1 := Nat.le_trans (Nat.le_max_left ..) big
  have bb := Nat.le_trans (Nat.le_max_right ..) big
  have b2 := Nat.le_trans (Nat.le_max_left ..) bb
  have b3 := Nat.le_trans (Nat.le_max_right ..) bb
  have u := Rat.le_trans (natCeil_between (16/μ) (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt (Rat.inv_pos.mpr μ0)))).1 (Rat.natCast_le_natCast.mpr b2)
  have w := Rat.le_trans (natCeil_between (10*G/pool) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt G0))
    (Rat.le_of_lt (Rat.inv_pos.mpr p0)))).1 (Rat.natCast_le_natCast.mpr b3)
  have t := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt μ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt μ0)] at t
  have q := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt p0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p0)] at q
  have price : R*μ+36*pool≤e := by unfold pool dPoolTick; simp only [Rat.div_def]; grind only
  have slot : 27*A*μ≤R*μ := by
    have s := Rat.mul_nonneg (Rat.le_of_lt A0) (Rat.le_of_lt A0)
    have r : 27*A≤R := by unfold R dNoiseInv; grind only
    exact Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt μ0)
  have pp := Rat.mul_le_mul_of_nonneg_right po (Rat.natCast_nonneg (a:=b))
  exact ⟨by grind only,by grind only,by grind only,price,by grind only,by grind only,
    by grind only,(by simpa only [Rat.mul_comm] using t),b1⟩

end Orders
end BHPT.PathCase.StageG
