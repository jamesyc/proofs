module
public import BHPT.PathChestOrient

@[expose] public section

/-! Switch thresholds obtained from undirected data.  Besides
the original mask tests, only an undirected common-neighbour
lower bound is needed to make the exact switch step available. -/

namespace BHPT.PathCase
variable {b j t P Q r H a u x y : Nat} {C : Chest b j}

def trialUnit (b u : Nat) := b / u + 1
def trialPrecision (a w : Nat) := 256*a*a*w

theorem trial_overshoot (b : Nat) (u0 : 0 < u) : b < trialUnit b u*u :=
  (Nat.div_lt_iff_lt_mul u0).mp (Nat.lt_succ_self _)

theorem trial_fee (big : u ≤ b) : trialUnit b u * u ≤ 2*b := by
  rw [trialUnit,Nat.add_mul,Nat.one_mul]
  have h := Nat.div_mul_le_self b u
  omega

theorem side_diff (b0 : 0 < b) (u0 : 0 < u) (unit : u ≤ H)
    (jr : j*r ≤ b*b) (X : Band H (j*r) b x) (Y : Band H (j*r) b y) :
    x ≤ y + 2*trialUnit b u := by
  · have h0 : 0 < H*b := Nat.mul_pos (Nat.lt_of_lt_of_le u0 unit) b0
    have hs : b*b ≤ H*b*trialUnit b u := by
      rw [Nat.mul_comm H b, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.le_of_lt (trial_overshoot b u0)) (Nat.mul_le_mul_left _ unit)
    apply Nat.le_of_mul_le_mul_left _ h0
    rw [Nat.mul_add,Nat.mul_left_comm (H*b) 2]
    have ux := X.upper
    have ly := Y.lower
    omega

/-- Common cross and task counts already control the bias of
the fair orientation relative to the required *integer* degrees. -/
theorem MaskCounts.bias (M : MaskCounts C t P Q r H)
    (small : r ≤ b) (u0 : 0 < u) (unit : u ≤ H) (s : Bool) (z : Fin b) :
    Window ((C.side s).degree z) (2*C.demand s z) (2*trialUnit b u) := by
  have eq : (C.side s).degree z = C.incidence s z + (C.jobs z).length := by
    cases s
    · simpa only [Chest.side,Chest.incidence,Chest.jobs,Bool.false_eq_true,ite_false,
        List.countP_eq_length_filter] using C.minus_degree z
    · simpa only [Chest.side,Chest.incidence,Chest.jobs,ite_true,
        List.countP_eq_length_filter] using C.plus_degree z
  have jr := Nat.mul_le_mul M.hierarchy.guests small
  have b0 := M.hierarchy.ledger.positive
  have xs := side_diff b0 u0 unit jr (M.side s z) (M.duties z)
  have ys := side_diff b0 u0 unit jr (M.duties z) (M.side s z)
  rw [eq]
  cases s <;> simp only [Chest.demand,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> omega

def SideDensity (C : Chest b j) (a : Nat) :=
  ∀ s u w ne, 8*b ≤ a*(SideProbe.path s u w ne).raw C

theorem switch_ready (M : MaskCounts C t P Q r H) (small : r ≤ b)
    (dense : SideDensity C a) (a0 : 0 < a)
    (large : 256*a*a ≤ u) (big : u ≤ b) (unit : u ≤ H) :
    SwitchRoom C (trialUnit b u) (2*trialUnit b u) (4*trialUnit b u*a) (b/a) := by
  have u0 := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (show 0<256 by decide) a0) a0) large
  refine ⟨M.bias small u0 unit,?_,?_⟩
  · have r := trial_overshoot b a0
    have ep : 0 < trialUnit b u := Nat.succ_pos _
    have p := Nat.mul_lt_mul_of_pos_left r ep
    change trialUnit b u * b < trialUnit b u * ((b/a+1)*a) at p
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc (4*trialUnit b u),
      Nat.mul_comm a (b/a+1),Nat.mul_assoc 4]
    omega
  · intro s x y ne
    have t : 256*(a*(trialUnit b u*a)) ≤ 2*b := by
      have z := Nat.le_trans (Nat.mul_le_mul_left (trialUnit b u) large) (trial_fee big)
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
        256*(a*(trialUnit b u*a)) = trialUnit b u*(256*a*a))) z
    have h : a*trialUnit b u ≤ a*(trialUnit b u*a) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ a0)
    have p := dense s x y ne
    have q : a*(b/a) ≤ b := Nat.mul_div_le b a
    have b0 := M.hierarchy.ledger.positive
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    simp only [Nat.mul_add, Nat.mul_left_comm a 4, Nat.mul_left_comm a 2,
      Nat.mul_assoc 4 (trialUnit b u) a]
    omega

theorem trial_loss {w l : Nat} (a0 : 0 < a)
    (big : trialPrecision a w ≤ b) (few : l ≤ 8) :
    (trialUnit b (trialPrecision a w) +
      l*(2*trialUnit b (trialPrecision a w) + trialUnit b (trialPrecision a w)
        + 2*(4*trialUnit b (trialPrecision a w)*a)))*w ≤ b := by
  let e := trialUnit b (trialPrecision a w)
  have p := trial_fee big
  have h : 256*(e*a*a*w) = e*trialPrecision a w := by unfold trialPrecision; ac_rfl
  have q : e*a*w ≤ e*a*a*w := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ a0)
  have r : e*w ≤ e*a*w := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ a0)
  have l' := Nat.mul_le_mul_right w (Nat.mul_le_mul_right (2*e+e+2*(4*e*a)) few)
  change (e + l*(2*e+e+2*(4*e*a)))*w ≤ b
  simp only [Nat.add_mul,Nat.mul_assoc 8,Nat.mul_assoc 2,Nat.mul_assoc 4] at l' ⊢
  change e*trialPrecision a w ≤ 2*b at p
  rw [← h] at p
  omega

def frameCutoff (K a w : Nat) : Nat :=
  max (trialPrecision a w) (orientationCutoff K 8 (trialPrecision a w))

/-- Corrected simultaneous orientation, with additive error at
most b/w relative to the *actual* preorientation survivor counts.
All thresholds are explicit functions of a reciprocal co-neighbour
density, the desired accuracy, and the test family degree. -/
theorem orient_from_counts {K w : Nat} {R : List (SideProbe b)}
    (M : MaskCounts C t P Q r H) (small : r ≤ b) (dense : SideDensity C a)
    (a0 : 0 < a) (w0 : 0 < w) (unit : trialPrecision a w ≤ H)
    (big : frameCutoff K a w ≤ b) (size : R.length ≤ b^K)
    (eight : ∀ T ∈ R, T.poles.length ≤ 8) (list : Roster R) :
    ∃ A, C.Frame A ∧ ∀ T ∈ R, T.released C A (b/w) := by
  have u0 : 0 < trialPrecision a w :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) a0) a0) w0
  have large : 256*a*a ≤ trialPrecision a w := Nat.le_mul_of_pos_right _ w0
  have f : trialPrecision a w ≤ b := Nat.le_trans (Nat.le_max_left ..) big
  have q : orientationCutoff K 8 (trialPrecision a w) ≤ b :=
    Nat.le_trans (Nat.le_max_right ..) big
  have room := switch_ready M small dense a0 large f unit
  obtain ⟨A,p,g⟩ := orient_chest u0 (Nat.le_of_lt (trial_overshoot b u0)) q
    size eight list room
  refine ⟨A,p,fun T ht => ?_⟩
  exact (g T ht).enlarge (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le w0).mpr
    (trial_loss a0 f (eight T ht))))

end BHPT.PathCase
