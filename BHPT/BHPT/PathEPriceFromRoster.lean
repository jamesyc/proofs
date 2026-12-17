module
public import BHPT.PathEFReserveSchedule

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame
variable {b : Nat}

/-- The two unlabelled B reads are priced separately, and only
then rejoined with the signed E debit. In positive units the
actual stock count may be larger than the surviving short jobs. -/
theorem RawWindow.nominal_from_roster (W : RawWindow) {fm fp pn fn u d T : Rat} {r : Nat}
    (b0 : 0<b) (u0 : 0<u) (d0 : 0<d) (k : Option Bool)
    (rate0 : 0≤coreRate fm fp k)
    (pin : W.anchors/2≤u*T/(b:Rat))
    (core : W.eligible≤u^2*T) :
    (W.price fm fp pn fn r k).nominal (u*(b:Rat)) d≤(coreRate fm fp k+1)*T/((b:Rat)*(b:Rat)*d) := by
  let a := (u*(b:Rat)*d)⁻¹
  let c := ((u*(b:Rat))^2*d)⁻¹
  have a0 : 0≤a := Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.mul_pos u0 (Rat.natCast_pos.mpr b0)) d0))
  have c0 : 0≤c := Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.pow_pos (Rat.mul_pos u0 (Rat.natCast_pos.mpr b0))) d0))
  have pin' : (W.price fm fp pn fn r k).pin≤u*T/(b:Rat) := by
    unfold RawWindow.price
    simpa only [Rat.div_def,Rat.one_mul,Rat.mul_comm] using pin
  have core' : (W.price fm fp pn fn r k).core≤coreRate fm fp k*(u^2*T) :=
    Rat.mul_le_mul_of_nonneg_left core rate0
  have lim := rat_add_le (Rat.mul_le_mul_of_nonneg_left pin' a0)
    (Rat.mul_le_mul_of_nonneg_left core' c0)
  change (W.price fm fp pn fn r k).nominal (u*(b:Rat)) d≤_ at lim
  apply Rat.le_trans lim
  have eq := e_ideal_invoice u0 (Rat.natCast_pos.mpr b0) d0 (T:=T) (A:=coreRate fm fp k)
  unfold pricedCounts weightedTriple lockPrice at eq
  simp only [Rat.pow_zero,Rat.one_mul,Rat.mul_one,Rat.mul_zero, Rat.add_zero,Rat.pow_succ,
    Rat.div_def,Rat.inv_mul_rev] at eq ⊢
  unfold a c
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
  grind only

theorem RawWindow.fit_from_roster (W : RawWindow) {fm fp pn fn u d T ρ η e : Rat} {r : Nat}
    (b0 : 0<b) (u0 : 0<u) (d0 : 0<d) (k : Option Bool)
    (rate0 : 0≤coreRate fm fp k)
    (pin : W.anchors/2≤u*T/(b:Rat)) (core : W.eligible≤u^2*T)
    (ideal : (coreRate fm fp k+1)*T/((b:Rat)*(b:Rat)*d)≤1-(11/10)*ρ)
    (e0 : 0≤e) (e16 : e≤1/16) (ρ0 : 0≤ρ)
    (test : let Q := W.price fm fp pn fn r k
      0≤Q.pinErr ∧ 0≤Q.coreErr ∧ 0≤Q.driftErr ∧ Q.pinErr≤Q.pin ∧ Q.coreErr≤Q.core)
    (noise : (W.price fm fp pn fn r k).noise (u*(b:Rat)) d+36*e≤ρ/10)
    (width : 2*(W.price fm fp pn fn r k).noise (u*(b:Rat)) d+54*e≤η) :
    let Q := W.price fm fp pn fn r k
    Q.upper (u*(b:Rat)) d (1-e) (1+e)≤1-ρ ∧
      Q.width (u*(b:Rat)) d (1-e) (1+e)≤η := by
  dsimp only at test ⊢
  have bound := Rat.le_trans (W.nominal_from_roster (pn:=pn) (fn:=fn) (r:=r) b0 u0 d0 k rate0 pin core) ideal
  exact CountWindow.normalized_fit _ (Rat.mul_pos u0 (Rat.natCast_pos.mpr b0)) d0 e0 e16 ρ0
    test.1 test.2.1 test.2.2.1 test.2.2.2.1 test.2.2.2.2
    (by simp only [Rat.div_def] at *; grind only) width

end BHPT.PathCase.StageG
