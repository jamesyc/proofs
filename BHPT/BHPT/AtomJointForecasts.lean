module
public import BHPT.AtomTupleBudget
public import BHPT.BinaryInitialSampling

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble TerminalMoments
variable {α ι : Type} [DecidableEq α]

theorem raw_read_squared_credit (L : List α) (p : α→Rat) (T : List (RangedRead α))
    (A : Rat) (p1 : ∀ a∈L,p a≤1) (width : ∀ a∈L,addressWidth T a≤A) :
    (L.map (fun a => p a*addressWidth T a*addressWidth T a)).sum≤A*rangeTotal L T := by
  have s (a : α) (ha : a∈L) :
      p a*addressWidth T a*addressWidth T a ≤ A*addressWidth T a := by
    let W := addressWidth T a
    have z : 0≤W := address_width_nonneg T a
    have h := Rat.mul_le_mul_of_nonneg_right (p1 a ha) z
    rw [Rat.one_mul] at h
    have q := Rat.mul_le_mul_of_nonneg_right h z
    exact Rat.le_trans q (Rat.mul_le_mul_of_nonneg_right (width a ha) z)
  have b := rat_sum_map_le L _ _ s
  rw [rat_sum_map_scale,exact_width_double_count] at b
  exact b

/-- All the chosen native protection forecasts use the same
realized sample. Width and total credit are the separately verified
per-row budgets, not a claim that the summands are independent. -/
theorem choose_joint_protection_forecasts (K : Nat) (M δ : Rat) (M0 : 0≤M) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀,∀ (L : List α) (p : α→Rat) (T : List ι)
      (row : ι→List (RangedRead α)),
      L.Nodup→(∀ a∈L,0≤p a∧p a≤1)→T.length≤Q^K→
      (∀ t∈T,∀ a∈L,addressWidth (row t) a≤M/(Q:Rat))→
      (∀ t∈T,∃ A : Rat,(∀ a∈L,addressWidth (row t) a≤A) ∧ A*rangeTotal L (row t)≤M/(Q:Rat))→
      ∃ ω∈outcomes L,∀ t∈T,
        Box (scoreOf (row t) ω-expectation p L (scoreOf (row t))) δ := by
  obtain ⟨Q₀,choose⟩ := initial_terminal_sample K M δ M0 δ0
  refine ⟨Q₀,?_⟩
  intro Q hQ L p T row nd law count each cost
  have var (t : ι) (ht : t∈T) :
      (L.map (fun a => p a*addressWidth (row t) a*addressWidth (row t) a)).sum≤M/(Q:Rat) := by
    obtain ⟨A,Arows,Apay⟩ := cost t ht
    exact Rat.le_trans (raw_read_squared_credit L p (row t) A (fun a ha => (law a ha).2) Arows) Apay
  obtain ⟨ω,w,d⟩ := choose Q hQ L p T (fun t => scoreOf (row t)) (fun t => addressWidth (row t))
    nd law count (fun t ht a ha => ⟨read_score_spread (row t) a,each t ht a ha⟩) var
  exact ⟨ω,w,fun t ht => ⟨Rat.le_of_lt (d t ht).1,Rat.le_of_lt (d t ht).2⟩⟩

end BHPT.AtomPrep.PinMerge
