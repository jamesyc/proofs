module
public import BHPT.PathDCanonicalDraw
public import BHPT.PathDCanonicalBudget

@[expose] public section

namespace BHPT.PathCase.StageG.Arm
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {b j q : Nat} {F p ξ : Rat}

def Draw.rowDebt (D : Draw b j q F p ξ) := (D.excess:Rat)+(D.N:Rat)*D.ε
def Draw.colDebt (D : Draw b j q F p ξ) := ((4*D.drop:Nat):Rat)+(D.N:Rat)*D.ε

theorem Draw.rowDebt0 (D : Draw b j q F p ξ) : 0≤D.rowDebt :=
  Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt D.positive))

theorem Draw.colDebt0 (D : Draw b j q F p ξ) : 0≤D.colDebt :=
  Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt D.positive))

structure Nominal.RealPrices (M : Nominal) (μ ξ : Rat)
    (D : Draw M.b M.j M.q M.prior (M.bumped μ) ξ) (pool e : Rat) : Prop where
  pin : M.pinTicket μ ξ D.colDebt+M.colTicket μ ξ D.colDebt ≤
    M.anchor+M.vacancy*M.terminal*(M.j:Rat)
  mix : (M.j:Rat)*M.hitTicket μ ξ D.rowDebt+M.hits*M.colTicket μ ξ D.colDebt ≤
    M.hits*(M.vacancy*M.vacancy*(M.j:Rat))
  slot : M.hitTicket μ ξ D.rowDebt≤M.hits
  edge : M.edgeNoise (M.pinTicket μ ξ D.colDebt) (M.colTicket μ ξ D.colDebt)
    (M.hitTicket μ ξ D.rowDebt)+36*pool≤e
  slotEdge : M.slotNoise (M.hitTicket μ ξ D.rowDebt)+36*pool≤e
  poolMargin : 5+M.poolTicket μ ξ D.rowDebt≤pool*(M.weight*M.density^2)

end BHPT.PathCase.StageG.Arm

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

theorem d_receipt_prices (large : U.threshold≤b)
    {μ ξ pool e : Rat} (μ0 : 0≤μ) (ξ0 : 0≤ξ)
    (μcap : 8*μ*((U.u:Rat)*(U.u:Rat))≤1)
    (pool0 : 0≤pool) (pool16 : pool≤1/16) (e2 : e≤1/2)
    (D : Arm.Draw b (U.middle b) (U.pending b) (U.armNominal large).prior
      ((U.armNominal large).bumped μ) ξ)
    (pay : (U.armNominal large).RealPrices μ ξ D pool e) :
    let M := U.armNominal large
    let R := D.rowDebt
    let C := D.colDebt
    Arm.Margins b (U.middle b) (U.pending b) M.before M.prior (M.bumped μ) μ ξ M.endCenter
      M.density M.weight (M.rowTicket μ ξ R) (M.colTicket μ ξ C)
      (M.poolTicket μ ξ R) M.anchor (M.pinTicket μ ξ C) M.hits (M.hitTicket μ ξ R) R C ∧
    Arm.Fit (U.middle b) (U.pending b) M.weight M.density (1-pool) (1+pool) (1-M.edgeCharge)
      (1-M.slotCharge) e M.vacancy M.terminal (M.colTicket μ ξ C) M.anchor
      (M.pinTicket μ ξ C) M.hits (M.hitTicket μ ξ R) ∧
    Arm.Margin M.weight M.density (1-pool) (1+pool) (M.poolTicket μ ξ R) := by
  let M := U.armNominal large
  have F1 := U.prior_unit large
  have u1 := (U.path_density_unit large).2
  have B := U.bump_rate_max large μcap
  have V : μ≤M.vacancy := by
    have v := Rat.mul_le_mul_of_nonneg_right F1 (Rat.le_of_lt M.prior_pos)
    rw [Rat.one_mul] at v
    have vp : M.prior^2≤M.prior := by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using v
    have h := Rat.le_trans B vp
    have eq : M.prior=M.vacancy+M.terminal := rfl
    change M.terminal+μ≤M.prior at h
    grind only
  have c0 := D.colDebt0
  have r0 := D.rowDebt0
  have bn := Rat.natCast_nonneg (a:=M.b)
  have truePin : 0≤M.pinTicket μ ξ D.colDebt := by
    have end0 : 0≤M.endCenter := Rat.mul_nonneg M.terminal_nonneg Rat.natCast_nonneg
    have h := Rat.mul_nonneg μ0 end0
    unfold Arm.Nominal.pinTicket
    grind only
  have trueCol : 0≤M.colTicket μ ξ D.colDebt := by
    have je := Rat.mul_nonneg (Rat.natCast_nonneg (a:=M.j))
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤4) μ0)
    unfold Arm.Nominal.colTicket
    grind only
  have trueHit : 0≤M.hitTicket μ ξ D.rowDebt := by
    have bp := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) μ0) bn
    unfold Arm.Nominal.hitTicket
    grind only
  exact ⟨M.margins_bumped μ0 V B F1 u1 ξ0 r0, M.fit_priced pool0 pool16 truePin trueCol trueHit
    pay.pin pay.mix pay.slot e2 pay.edge pay.slotEdge (U.arm_edge_charge_small large)
    (U.arm_slot_charge_small large), M.pool_margin pool0 u1 pay.poolMargin⟩

end BHPT.PathCase.StageG.Orders
