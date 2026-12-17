module
public import BHPT.PathCaseMultiplicityMetered
public import BHPT.PathCaseMultiplicityDemandBook

@[expose] public section

/-! One host-independent numerator for all marked ordinary and
reserve queries. No query-dependent selection of the schedule. -/
namespace BHPT.PathCase
open Coins Nibble Binary AtomPrep

theorem residual_time_decreasing (s : Rat) (s0 : 0≤s) (s1 : s≤1)
    (Br i j : Nat) (h : i≤j) : residualTime s Br j≤residualTime s Br i := by
  have pow1 (m : Nat) : s^m≤1 := by
    induction m with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ m ih =>
      rw [Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih s0) (by simpa only [Rat.one_mul] using s1)
  unfold residualTime
  have order := Nat.mul_le_mul_left (Br-1) h
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le order
  rw [e,rat_power_add]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (pow1 d) (Rat.pow_nonneg s0)) (by rw [Rat.mul_one]; exact Rat.le_refl)

def proposalAmplifier {Br D : Nat} {C Q U η : Rat} (P : RoundingSchedule Br D C Q U η) :=
  P.lam/residualTime P.surv Br P.J

theorem proposalAmplifier_nonneg {Br D : Nat} {C Q U η : Rat} (P : RoundingSchedule Br D C Q U η) :
    0≤proposalAmplifier P := by
  unfold proposalAmplifier
  exact Rat.mul_nonneg (Rat.le_of_lt P.lam0) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos P.surv0)))

theorem proposalAmplifier_bound {Br D : Nat} {C Q U η : Rat} (P : RoundingSchedule Br D C Q U η)
    (i : Fin P.J) : P.lam/residualTime P.surv Br i.val≤proposalAmplifier P :=
  div_le_of_denominator (Rat.le_of_lt P.lam0) (Rat.pow_pos P.surv0)
    (residual_time_decreasing P.surv (Rat.le_of_lt P.surv0) P.surv1 Br i.val P.J (Nat.le_of_lt i.isLt))

def queryNumerator (K : Nat) (d role L ν : Rat) : Rat :=
  d*role+2*((2*K:Nat):Rat)*(L/ν)

theorem queryNumerator_pays (v K : Nat) (d role L ν : Rat)
    (d0 : 0≤d) (role0 : 0≤role) (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<v) :
    let p := queryNumerator K d role L ν / (v:Rat)
    0≤p ∧ 0≤bulkOnePrice v K L ν ∧ 2*bulkOnePrice v K L ν≤p ∧
    ∀ q≤role,d*(q/(v:Rat))≤p := by
  intro p
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have Lν := Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr ν0))
  have D0 := Rat.mul_nonneg d0 role0
  have R0 : 0≤2*((2*K:Nat):Rat)*(L/ν) := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) Rat.natCast_nonneg) Lν
  have p0 := Rat.mul_nonneg (Rat.add_nonneg D0 R0) inv
  have b0 : 0≤bulkOnePrice v K L ν := Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Lν inv)
  refine ⟨p0,b0,?_,?_⟩
  · have h := Rat.mul_le_mul_of_nonneg_right (show 2*((2*K:Nat):Rat)*(L/ν)≤queryNumerator K d role L ν by
      unfold queryNumerator
      grind) inv
    dsimp [p,bulkOnePrice] at *
    simp only [Rat.div_def] at h ⊢
    grind
  · intro q h
    have hm := Rat.mul_le_mul_of_nonneg_left h d0
    have h' := Rat.mul_le_mul_of_nonneg_right (show d*q≤queryNumerator K d role L ν by
      unfold queryNumerator
      grind) inv
    dsimp [p]
    simp only [Rat.div_def] at h' ⊢
    grind

end BHPT.PathCase
