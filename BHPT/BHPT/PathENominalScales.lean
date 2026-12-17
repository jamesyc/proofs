module
public import BHPT.PathCDEFiniteRooms

@[expose] public section

/-! Nominal E market and its signed protected residue. The crossing
bound retains the minus J₀ term of the calibrated diagonal means;
the coarse sanity-check interval is used only for a small error term. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine RoleFrame

theorem e_core_times {fm fp T A E : Rat}
    (A0 : 0≤A) (_E0 : 0≤E)
    (lo : Near (fm*T) (5*T/4-A/4) E)
    (hi : Near (fp*T) (5*T/4-A/4) E)
    (k : Option Bool) :
    coreRate fm fp k*T≤5*T/2+A/2+2*E := by
  obtain ⟨l₁,l₂⟩ := lo
  obtain ⟨h₁,h₂⟩ := hi
  rcases k with _|(_|_) <;> simp only [coreRate,Rat.div_def] at * <;> grind only

theorem e_target_core {b j q n m t : Nat} {s : EScale b j q n m t}
    {fm fp : Rat} (z0 : 0≤s.z) (γ0 : 0≤s.γ) (ε0 : 0≤s.ε)
    (lo : s.central fm) (hi : s.central fp) (k : Option Bool) :
    coreRate fm fp k*(t:Rat)≤5*(t:Rat)/2+((j:Rat)*q)/2+2*((b:Rat)*s.z+s.γ/2+s.ε) := by
  have u := Rat.mul_nonneg (Rat.natCast_nonneg (a:=b)) z0
  have w : 0≤s.γ/2 := Rat.mul_nonneg γ0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  exact e_core_times (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    (Rat.add_nonneg (Rat.add_nonneg u w) ε0) lo hi k

theorem e_ideal_invoice {u b d T A : Rat} (u0 : 0<u) (b0 : 0<b) (_d0 : 0<d) :
    pricedCounts (u*b) d 1 1 (u*T/b) (A*u*u*T) 0 =
      (A+1)*T/(b*b*d) := by
  unfold pricedCounts weightedTriple lockPrice
  simp [Rat.pow_zero,Rat.one_mul,Rat.mul_one,Rat.mul_zero,
    Rat.add_zero,Rat.div_def,Rat.pow_succ,Rat.inv_mul_rev]
  have up := Rat.mul_inv_cancel u (Rat.ne_of_gt u0)
  have bp := Rat.mul_inv_cancel b (Rat.ne_of_gt b0)
  grind only

/-- A single maximum over all three shores, after charging any
difference between the measured E population and its original
nominal count. This uses the signed +A/2 on the crossing type,
not an estimate claiming all three types have the same debit. -/
theorem e_ideal_residual {fm fp t n A E ΔT T b d loss τ : Rat}
    (A0 : 0≤A) (_E0 : 0≤E) (b0 : 0<b) (d0 : 0<d)
    (dialM : 123/100≤fm ∧ fm≤127/100) (dialP : 123/100≤fp ∧ fp≤127/100)
    (lo : Near (fm*t) (5*t/4-A/4) E)
    (hi : Near (fp*t) (5*t/4-A/4) E)
    (pop : Near T t ΔT)
    (stock : (7*t+3*A+11*n)/2-loss≤b*b*d)
    (margin : loss+2*E+4*ΔT+τ*(b*b*d)≤A+11*n/2)
    (k : Option Bool) :
    (coreRate fm fp k+1)*T/(b*b*d)≤1-τ := by
  have kp : 0≤coreRate fm fp k := core_rate_nonneg dialM dialP k
  have k4 : coreRate fm fp k+1≤4 := by
    rcases k with _|(_|_) <;> simp only [coreRate] <;> grind only
  have dT : 0≤ΔT := by have a := pop.up; have c := pop.down; grind only
  have moved := Rat.mul_le_mul_of_nonneg_left pop.up (Rat.add_nonneg kp (by decide : (0:Rat)≤1))
  have cost := Rat.mul_le_mul_of_nonneg_right k4 dT
  have guarded := e_core_times A0 _E0 lo hi k
  have den := Rat.mul_pos (Rat.mul_pos b0 b0) d0
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
  grind only

theorem density_before_D_stock {b p pD : Rat} {P t n A : Nat}
    (total : 11*A+7*t+11*n≤P)
    (norm : (P:Rat)=p*b*(2*b+1)) (shift : b*b*pD=b*b*p-4*(A:Rat)) :
    (7*(t:Rat)+3*(A:Rat)+11*(n:Rat))/2-(p*b)/2≤b*b*pD := by
  have h := Rat.natCast_le_natCast.mpr total
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h
  grind only

end BHPT.PathCase.StageG
