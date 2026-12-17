module
public import BHPT.PathCLaunchELedger

@[expose] public section

/-! A scalar-only sufficient F support menu. We use the worst two-root
density, keep at least half the pre-D bank, then spend at most half of
that retained amount on the D debit. The already budgeted per-role
retention is applied after this debit, just as in the actual support test. -/
namespace BHPT.PathCase.StageG.CPanel

structure LongSlack (b g h l : Nat) (u₀ d₀ α τ Δ ΔD e : Rat) : Prop where
  u₀0 : 0≤u₀
  d₀0 : 0≤d₀
  d₀1 : d₀≤1
  αunit : 0≤α ∧ α≤1
  τunit : 0≤τ ∧ τ≤1
  smallErr : e≤u₀*(b:Rat)*d₀^2/2
  debit : ΔD*(hostOrder b:Rat)≤u₀*(b:Rat)*d₀^2*α^2/4
  reserve : ((4*(hostOrder b/h):Nat):Rat)+Δ*(hostOrder b:Rat)≤u₀*(b:Rat)*d₀^2*α^2*τ^2/4
  pair : e≤u₀*u₀*(g:Rat)/2
  common : (g:Rat)≤(l:Rat)*(u₀*u₀*(g:Rat)/2)

private theorem pow_two_lower {a b : Rat} (a0 : 0≤a) (a1 : a≤1)
    (ab : a≤b) {k : Nat} (hk : k≤2) : a^2≤b^k := by
  have b0 := Rat.le_trans a0 ab
  have q := Rat.mul_le_mul_of_nonneg_left a1 a0
  have p := Rat.pow_nonneg a0 (n:=2)
  rw [Rat.mul_one] at q
  have eq : a^2=a*a := by simp [Rat.pow_succ]
  have v : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases v with rfl|rfl|rfl
  · rw [Rat.pow_zero,eq]
    exact Rat.le_trans q a1
  · rw [eq,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_trans q ab
  · have a' := Rat.mul_le_mul_of_nonneg_right ab a0
    have b' := Rat.mul_le_mul_of_nonneg_left ab b0
    simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using Rat.le_trans a' b' 

private theorem halves (x : Rat) : x/2+x/2=x := by
  have z : x+x=x*2 := by grind only
  rw [Rat.div_def,←Rat.add_mul,z,Rat.mul_assoc]
  rw [Rat.mul_inv_cancel 2 (by decide),Rat.mul_one]

theorem LongSlack.budget {b g h l : Nat} {u d u₀ d₀ α τ Δ ΔD e ξ err : Rat}
    (S : LongSlack b g h l u₀ d₀ α τ Δ ΔD e) (uLower : u₀≤u) (dLower : d₀≤d)
    (hξ : ξ≤e) (errLe : err≤e) :
    LongBudget b g h l u d ξ err Δ ΔD α τ := by
  have u0 := Rat.le_trans S.u₀0 uLower
  have b0 : (0:Rat)≤(b:Rat) := Rat.natCast_nonneg
  have g0 : (0:Rat)≤(g:Rat) := Rat.natCast_nonneg
  have ub := Rat.mul_le_mul_of_nonneg_right uLower b0
  have d00 := Rat.pow_nonneg S.d₀0 (n:=2)
  have base0 : 0≤u₀*(b:Rat)*d₀^2 := Rat.mul_nonneg (Rat.mul_nonneg S.u₀0 b0) d00
  constructor
  · exact S.αunit.1
  · exact S.τunit.1
  · intro k k2
    have m0 := Rat.mul_le_mul_of_nonneg_right ub d00
    have m1 := Rat.mul_le_mul_of_nonneg_left (pow_two_lower S.d₀0 S.d₀1 dLower k2) (Rat.mul_nonneg u0 b0)
    have m := Rat.le_trans m0 m1
    let v := u₀*(b:Rat)*d₀^2
    have a0 : 0≤v/2 := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg base0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
    have a : v/2≤u*(b:Rat)*d^k-err := by
      have x := halves v
      have q := S.smallErr
      change e≤v/2 at q
      change v≤_ at m
      grind only
    have b1 := Rat.mul_le_mul_of_nonneg_left (pow_two_lower S.αunit.1 S.αunit.2 Rat.le_refl k2) a0
    have b2 := Rat.mul_le_mul_of_nonneg_right a (Rat.pow_nonneg S.αunit.1 (n:=k))
    have bp := Rat.le_trans b1 b2
    have c0 : 0≤v*α^2/4 := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg base0 (Rat.pow_nonneg S.αunit.1))
        (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
    have q : (v/2)*α^2 = v*α^2/4+v*α^2/4 := by
      simp only [Rat.div_def]
      grind
    have c : v*α^2/4 ≤ (u*(b:Rat)*d^k-err)*α^k-ΔD*(hostOrder b:Rat) := by
      have dd := S.debit
      change ΔD*(hostOrder b:Rat)≤v*α^2/4 at dd
      grind only
    have c1 := Rat.mul_le_mul_of_nonneg_left
      (pow_two_lower S.τunit.1 S.τunit.2 Rat.le_refl k2) c0
    have c2 := Rat.mul_le_mul_of_nonneg_right c (Rat.pow_nonneg S.τunit.1 (n:=k))
    have eq : u₀*(b:Rat)*d₀^2*α^2*τ^2/4 = (v*α^2/4)*τ^2 := by
      simp only [v,Rat.div_def]
      grind only
    have h := Rat.le_trans c1 c2
    exact Rat.le_trans S.reserve (eq.symm ▸ h)
  · have u02 := Rat.mul_le_mul_of_nonneg_right uLower S.u₀0
    have u03 := Rat.mul_le_mul_of_nonneg_left uLower u0
    have raw := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans u02 u03) g0
    have hh : u₀*u₀*(g:Rat)/2≤u*u*(g:Rat)-ξ := by
      have pp := S.pair
      let x := u₀*u₀*(g:Rat)
      have identity := halves x
      change e≤x/2 at pp
      change x≤_ at raw
      grind only
    exact Rat.le_trans S.common (Rat.mul_le_mul_of_nonneg_left hh Rat.natCast_nonneg)

end BHPT.PathCase.StageG.CPanel
