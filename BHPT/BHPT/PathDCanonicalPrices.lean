module
public import BHPT.PathDPriceClock

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

/-- All D pricing inequalities with a single predetermined Bernoulli
bump. The only measured number is the allowed input radius ξ:
all price tickets are computed from the actual rounded draw. -/
theorem canonical_d_prices (large : U.threshold≤b) {e ξ : Rat}
    (e0 : 0<e) (ξ0 : 0≤ξ) (big : U.dPriceFloor e≤b)
    (ξCap : ξ≤(U.dBumpTick e/8)*(b:Rat)) :
    ∃ (small : 8*U.dBumpTick e*((U.u:Rat)*(U.u:Rat))≤1)
      (cut : Arm.Nominal.drawCutoff (U.dBumpTick e)≤b),
    (U.armNominal large).RealPrices (U.dBumpTick e) ξ
      (U.dCanonicalDraw large (U.dBump_positive e0) ξ0 small ξCap cut) (dPoolTick e) e := by
  let M := U.armNominal large
  let μ := U.dBumpTick e
  let pool := dPoolTick e
  have μ0 := U.dBump_positive e0
  have pool0 := Rat.mul_nonneg (Rat.le_of_lt e0) (by decide +kernel : (0:Rat)≤(144:Rat)⁻¹)
  obtain ⟨ap,mi,hi,en,sn,pp,small,heavy,cut⟩ := U.d_bump_obligations e0 big
  obtain ⟨AP,HI,MI,AMP,POOL⟩ := U.d_price_units large
  have j : M.j≤M.b := by
    change U.middle b≤b
    have h := (U.independent_pairs large).1
    have r := U.rounds b
    unfold hostOrder at h
    omega
  have q : M.q≤M.b := by
    change U.pending b≤b
    have h := (U.independent_pairs large).1
    have p := (U.row_sizes large).2.2.2.2.2
    unfold hostOrder at h
    omega
  have jq : M.j≤M.q := by
    change U.middle b≤U.pending b
    have h := (U.rounds b).2.1
    have p := (U.row_sizes large).2.2.2.2.2
    omega
  have T1 : M.terminal≤1 := by
    apply Rat.le_of_mul_le_mul_right _ M.b0
    rw [M.terminals,Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr q
  let D := U.dCanonicalDraw large μ0 ξ0 small ξCap cut
  have ticks := M.bump_ticket_bounds μ0 ξ0 ξCap heavy (U.bump_rate_max large small) j jq cut T1
  change M.rowTicket μ ξ D.rowDebt≤16*μ*(b:Rat) ∧
    M.colTicket μ ξ D.colDebt≤18*μ*(b:Rat) ∧ M.pinTicket μ ξ D.colDebt≤14*μ*(b:Rat) ∧
      M.poolTicket μ ξ D.rowDebt≤27*μ*(b:Rat) ∧ M.hitTicket μ ξ D.rowDebt≤27*μ*(b:Rat) at ticks
  obtain ⟨_,r,a,v,h⟩ := ticks
  have bn := Rat.natCast_nonneg (a:=b)
  have h0 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi bn) HI
  have a0 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ap bn) AP
  have m0 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right mi (Rat.mul_nonneg bn bn)) MI
  obtain ⟨_,_,_,_,G,A⟩ := U.d_units_pos
  exact ⟨small,cut,M.real_prices_from_tickets (Rat.le_of_lt μ0) pool0 (Rat.le_of_lt A) G a r h v
    j q (U.path_density_unit large).2 AMP POOL a0 m0 h0 en sn pp⟩

end BHPT.PathCase.StageG.Orders
