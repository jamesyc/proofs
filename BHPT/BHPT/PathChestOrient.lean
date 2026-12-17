module
public import BHPT.PathChestDyadic
public import BHPT.PathChestCoinTests

@[expose] public section

/-! Quantified orientation theorem.  A single, finite set of fair
orientations is selected for the *entire* probe roster and is then
corrected without sacrificing the protected common neighbourhoods. -/

namespace BHPT.PathCase
open Coins Nibble TerminalMoments

def orientationWidth (k : Nat) : Rat := 1+(k:Rat)*1*1*1
def orientationCutoff (K k u : Nat) := sampleCutoff K ((u:Rat)⁻¹) (orientationWidth k)

theorem orientation_width_nonneg (k : Nat) : 0 ≤ orientationWidth k := by
  have h : 0 ≤ (k:Rat) := Rat.natCast_nonneg
  unfold orientationWidth
  grind

theorem normalized_window {u E q n m b : Nat} {f g : Rat}
    (u0 : 0 < u) (approx : b ≤ E*u)
    (eq : (q:Rat)*(b:Rat)*f = (q:Rat)*m)
    (em : (q:Rat)*(b:Rat)*g = (n:Rat))
    (small : -((u:Rat)⁻¹) < f-g ∧ f-g < (u:Rat)⁻¹) :
    Window n (q*m) (q*E) := by
  have a : (b:Rat)*(u:Rat)⁻¹ ≤ (E:Rat) := by
    have eqn := Rat.natCast_le_natCast.mpr approx
    rw [Rat.natCast_mul] at eqn
    have p := Rat.natCast_pos.mpr u0
    have r := Rat.mul_le_mul_of_nonneg_right eqn (Rat.le_of_lt (Rat.inv_pos.mpr p))
    rwa [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.mul_one] at r
  have nn : 0 ≤ (q:Rat)*(b:Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have low := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt small.1) nn
  have high := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt small.2) nn
  have qbound : (q:Rat)*(b:Rat)*(u:Rat)⁻¹ ≤ (q:Rat)*E := by
    rw [Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left a Rat.natCast_nonneg
  simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,eq,em] at low high
  constructor <;> apply Rat.natCast_le_natCast.mp <;>
    simp only [Rat.natCast_add,Rat.natCast_mul] <;> grind

variable {b j K k u E H F S : Nat} {C : Chest b j} {R : List (SideProbe b)}

theorem orientation_trial (C : Chest b j) (u0 : 0 < u) (approx : b ≤ E*u)
    (big : orientationCutoff K k u ≤ b)
    (size : R.length ≤ b^K) (small : ∀ T ∈ R, T.poles.length ≤ k) :
    ∃ A, Trial C R E A := by
  have b0 : 0 < b := by
    have h := (sample_ready big).1
    have h' := Nat.log2_le_self b
    omega
  obtain ⟨ω,_,good⟩ := sample_finite (N := b) (K := K)
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr u0)) (orientation_width_nonneg k) big
    (SideCoin.table C) fairBit R (fun T => score (T.terms C))
    (SideCoin.nd C) (fun a _ => fair_ok a) size
    (fun T ht => T.width C b0 k (small T ht))
  refine ⟨SideCoin.sample C ω, SideCoin.actual C ω, ?_⟩
  intro T hT
  refine normalized_window u0 approx ?_ (T.mean_hits C b0) (good T hT)
  rw [T.score_hits,← Rat.mul_assoc, Rat.mul_assoc _ (b:Rat),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr b0)),Rat.mul_one]

/-- This constructs the oriented cyclic problem with *exact*
degrees. It is not a triangle-decomposition assumption. -/
theorem orient_chest (u0 : 0 < u) (approx : b ≤ E*u)
    (big : orientationCutoff K k u ≤ b)
    (size : R.length ≤ b^K) (small : ∀ T ∈ R, T.poles.length ≤ k)
    (roster : Roster R) (room : SwitchRoom C E H F S) :
    ∃ A, C.Frame A ∧ ∀ T ∈ R,
      T.released C A (E+T.poles.length*(H+E+2*F)) := by
  obtain ⟨A,p⟩ := orientation_trial C u0 approx big size small
  exact p.repair roster room

end BHPT.PathCase
