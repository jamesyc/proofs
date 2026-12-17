module
public import BHPT.PathCOddHallOrders

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge TerminalMoments CPanel
variable {c d h b m : Nat} (U : Orders c d h)
  {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)} {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

theorem Orders.hall_draw (large : U.threshold≤b) (size : U.hallSize≤hostOrder b) :
    0<U.hallPinTick ∧ U.hallPinTick≤hallEps U.freeFloor (U.physicalDensity b) ∧
    hallDrawCut U.hallPinTick≤hostOrder b ∧ 1≤U.hallPinTick*(hostOrder b:Rat) ∧
    4≤hallGamma U.freeFloor*(U.freeFloor^3*(U.physicalDensity b)^2)*(hostOrder b:Rat) := by
  let N := (hostOrder b:Rat)
  let D := U.physicalDensity b
  let F := U.hallPathFloor
  let δ := U.freeFloor
  let e := U.hallPinTick
  let B := hallGamma δ*(δ^3*F^2)
  have ⟨f0,w0⟩ := U.hall_floor_pos
  have e0 : 0<e := Rat.mul_pos (Rat.mul_pos w0 f0) (by decide +kernel)
  have g0 : 0<hallGamma δ := Rat.mul_pos w0 (by decide +kernel)
  have B0 : 0<B := Rat.mul_pos g0 (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos f0))
  have dL : F≤D := U.hall_density_floor large
  have prod := Rat.mul_le_mul_of_nonneg_left dL (Rat.le_of_lt w0)
  have eD := Rat.mul_le_mul_of_nonneg_right prod (by decide +kernel : (0:Rat)≤1000⁻¹)
  have A := Nat.le_trans (Nat.le_max_left ..) size
  have w := Nat.le_trans (Nat.le_max_right ..) size
  have w₁ := Nat.le_trans (Nat.le_max_left ..) w
  have w₂ := Nat.le_trans (Nat.le_max_right ..) w
  change hallDrawCut e≤hostOrder b at A
  change natCeil e⁻¹≤hostOrder b at w₁
  change 1+natCeil (4/B)≤hostOrder b at w₂
  refine ⟨e0,eD,A,?_,?_⟩
  · have ceil := (natCeil_between e⁻¹ (Rat.le_of_lt (Rat.inv_pos.mpr e0))).1
    have cap := Rat.le_trans ceil (Rat.natCast_le_natCast.mpr w₁)
    have p := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt e0)
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt e0)] at p
  · have ceil := (natCeil_between (4/B) (Rat.mul_nonneg (by decide +kernel)
      (Rat.le_of_lt (Rat.inv_pos.mpr B0)))).1
    have cap := Rat.le_trans ceil (Rat.natCast_le_natCast.mpr (show natCeil (4/B)≤hostOrder b by omega))
    have p := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt B0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt B0),Rat.mul_comm N] at p
    have f : F^2≤D^2 := by
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right dL (Rat.le_of_lt f0))
        (Rat.mul_le_mul_of_nonneg_left dL (Rat.le_trans (Rat.le_of_lt f0) dL))
    have v := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left f (Rat.pow_nonneg (n:=3) (Rat.le_of_lt w0))) (Rat.le_of_lt g0)
    exact Rat.le_trans p (Rat.mul_le_mul_of_nonneg_right v Rat.natCast_nonneg)

theorem Orders.paid_odd_by_clock (large : U.threshold≤b) (size : U.hallSize≤hostOrder b)
    {o : V} {raw : Fin m→V→Bool} {J₀ J₁ J₂ : List (Fin m)}
    (budget : BudgetB I) (nd : J₂.Nodup) (card : J₂.length=U.short b)
    {w : Fin m→Rat} (wl : ∀ i,U.freeFloor≤w i)
    {u ξ : Rat} (uL : U.freeFloor≤u) (u1 : u≤1) (eq : ∀ i∈J₂,w i=u)
    (err : ξ≤U.hallTick*(hostOrder b:Rat))
    (T : RawThin.BMarket I.residual raw J₀ J₁ J₂ (U.physicalDensity b) w ξ)
    (anchors : Near ((OddActual.anchored I o).length:Rat)
      (2*((U.short b*U.rows b+U.middle b*U.rows b+U.long b*U.long b:Nat):Rat)/(hostOrder b:Rat)) ξ) :
    ∃ H : OddHallInput I o raw, H.Z=J₂.filter (fun i=>raw i o) := by
  let d := U.physicalDensity b
  let N := (hostOrder b:Rat)
  let δ := U.freeFloor
  let γ := hallGamma δ
  have n2 : 2≤hostOrder b := by
    have h := (U.slots large).2.2.2.2.2
    unfold hostOrder
    omega
  have cd : J₂.length≤hostOrder b := by
    rw [card]
    exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..))
  obtain ⟨e0,eC,draw,round,abundance⟩ := U.hall_draw large size
  obtain ⟨supply,guest,anchor⟩ := U.hall_orders large uL
  obtain ⟨capA,capT⟩ := U.hall_strength large
  have capQ : U.hallTick≤U.hallGuestFloor/4 := by
    unfold Orders.hallTick;rw [Rat.min_def,Rat.min_def]
    split <;> (try split) <;> grind only
  have a := Rat.le_trans err (Rat.mul_le_mul_of_nonneg_right capA Rat.natCast_nonneg)
  have t := Rat.le_trans err (Rat.mul_le_mul_of_nonneg_right capT Rat.natCast_nonneg)
  have q := Rat.le_trans err (Rat.mul_le_mul_of_nonneg_right capQ Rat.natCast_nonneg)
  have z := anchors.up
  have A : ((OddActual.anchored I o).length:Rat)≤(d*N)/4 := by
    simp only [Rat.div_def] at *
    grind only
  have B : 4*ξ≤u*u*(J₂.length:Rat) := by
    rw [card]
    simp only [Rat.div_def] at q
    grind only
  have C : ξ≤γ*(d*N)*(δ*δ) := by grind only
  exact paid_odd_market budget nd cd U.hall_floor_pos.2 (Rat.le_trans uL u1)
    (U.path_density_unit large).1 wl uL u1 eq e0 eC n2 draw round abundance T A (by rwa [card]) B C

end BHPT.PathCase.StageG
