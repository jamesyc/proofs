module
public import BHPT.AtomHubInnerBudget

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {α β γ : Type} [DecidableEq α]

def VerifiedReadBudget (P : List α) (row : List (RangedRead α)) (Q : Nat) : Prop :=
  ∃ W : Rat,0≤W ∧ (∀ a,addressWidth row a≤W) ∧ W≤1/(Q:Rat) ∧
    W*rangeTotal P row≤1/(Q:Rat)

/-- Two genuinely different types of test can be carried by the same
coin tape. In particular taking the intersection of two separately
chosen favorable outcomes is neither needed nor assumed. -/
theorem choose_two_read_families (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀,∀ {α β γ : Type} [DecidableEq α],∀ (P : List α) (p : α→Rat)
      (X : List β) (Y : List γ) (A : β→List (RangedRead α)) (B : γ→List (RangedRead α)),
      P.Nodup→(∀ a∈P,0≤p a ∧ p a≤1)→X.length+Y.length≤Q^K→
      (∀ x∈X,VerifiedReadBudget P (A x) Q)→(∀ y∈Y,VerifiedReadBudget P (B y) Q)→
      ∃ ω∈outcomes P,
        (∀ x∈X,Box (scoreOf (A x) ω-expectation p P (scoreOf (A x))) δ) ∧
        (∀ y∈Y,Box (scoreOf (B y) ω-expectation p P (scoreOf (B y))) δ) := by
  obtain ⟨Q₀,choose⟩ := TerminalMoments.initial_terminal_sample K 1 δ (by decide) δ0
  refine ⟨Q₀,?_⟩
  intro Q big α β γ deq P p X Y A B nd law count xb yb
  let J := X.map Sum.inl ++ Y.map Sum.inr
  let Z : β⊕γ→List (RangedRead α) := Sum.elim A B
  have all (t : β⊕γ) (m : t∈J) : VerifiedReadBudget P (Z t) Q := by
    rcases List.mem_append.mp m with l|r
    · obtain ⟨x,hm,rfl⟩ := List.mem_map.mp l
      exact xb x hm
    · obtain ⟨y,hm,rfl⟩ := List.mem_map.mp r
      exact yb y hm
  have sq (t : β⊕γ) (m : t∈J) :
      (P.map fun a => p a*addressWidth (Z t) a*addressWidth (Z t) a).sum≤1/(Q:Rat) := by
    obtain ⟨W,_,bound,_,cost⟩ := all t m
    exact Rat.le_trans (raw_read_squared_credit P p (Z t) W (fun a aM => (law a aM).2)
      (fun a _ => bound a)) cost
  obtain ⟨ω,hω,hit⟩ := choose Q big P p J (fun t => scoreOf (Z t)) (fun t => addressWidth (Z t))
    nd law (by simpa only [J,List.length_append,List.length_map] using count)
    (fun t m a _ => by
      obtain ⟨W,_,bound,width,_⟩ := all t m
      exact ⟨read_score_spread (Z t) a,Rat.le_trans (bound a) width⟩) sq
  have pass t (m : t∈J) : Box (scoreOf (Z t) ω-expectation p P (scoreOf (Z t))) δ := ⟨Rat.le_of_lt (hit t m).1,Rat.le_of_lt (hit t m).2⟩
  exact ⟨ω,hω,fun x m => pass (.inl x) (List.mem_append_left _ (List.mem_map.mpr ⟨x,m,rfl⟩)),
    fun y m => pass (.inr y) (List.mem_append_right _ (List.mem_map.mpr ⟨y,m,rfl⟩))⟩

theorem read_budget_of_envelope (P : List α) (row : List (RangedRead α)) (Q : Nat) (W V : Rat)
    (W0 : 0≤W) (width : ∀ a,addressWidth row a≤W) (total : rangeTotal P row≤V)
    (fit : TupleCreditFits Q (W,V)) : VerifiedReadBudget P row Q :=
  ⟨W,W0,width,fit.1,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left total W0) fit.2⟩

end BHPT.AtomPrep.PinMerge
