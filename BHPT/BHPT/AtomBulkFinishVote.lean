module
public import BHPT.AtomBulkFinishScale
public import BHPT.AtomTwoReadFamilies

@[expose] public section

namespace BHPT.TerminalMoments

open Coins Nibble

/-- The simultaneous first-exposure concentration rule for normalized
terminal indicators. A caller must bound the influence and integrated
square-influence of every concrete statistic, even for tests that use
the same coin more than once. The rule chooses one common orientation
and reservation sample. -/
theorem initial_sample_at_cutoff
    (K : Nat) (A z : Rat) (A0 : 0≤A) (z0 : 0<z) :
    ∀ N≥matchingSizeCut K z A, ∀ {α ι : Type} [DecidableEq α], ∀ (L : List α) (p : α→Rat) (T : List ι)
      (test : ι→(α→Bool)→Rat) (d : ι→α→Rat),
      L.Nodup → (∀ a∈L,0≤p a ∧ p a≤1) → T.length≤N^K →
      (∀ t∈T,∀ a∈L,HasWidth (test t) a (d t a) ∧ d t a≤A/(N:Rat)) →
      (∀ t∈T,(L.map fun a => p a*d t a*d t a).sum≤A/(N:Rat)) →
      ∃ ω∈outcomes L,∀ t∈T, -z<test t ω-expectation p L (test t) ∧
        test t ω-expectation p L (test t)<z := by
  have h := matchingSizeCut_spec K z A
  intro N big α ι dEq L p T test d nd law size width variance
  have ready := h N big
  exact sample_of_size_ready A0 z0 ready L p T test nd law size
    (fun t ht => ⟨d t,width t ht,variance t ht⟩)

end BHPT.TerminalMoments

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble
variable {α β γ ι : Type} [DecidableEq α]

def GoodRead (P : List α) (p : α→Rat) (δ : Rat) (ω : α→Bool)
    (r : List (RangedRead α)) : Prop :=
  Box (scoreOf r ω-expectation p P (scoreOf r)) δ

/-- A single draw must pass all three banks, even if the three
statistics use completely different types of row names. -/
theorem choose_three_read_banks (K : Nat) (δ : Rat) (δ0 : 0<δ)
    (Q : Nat) (big : Q≥matchingSizeCut K δ 1) (P : List α) (p : α→Rat)
    (X : List β) (Y : List γ) (Z : List ι) (A : β→List (RangedRead α))
    (B : γ→List (RangedRead α)) (C : ι→List (RangedRead α))
    (nd : P.Nodup) (law : ∀ a∈P,0≤p a ∧ p a≤1) (count : X.length+Y.length+Z.length≤Q^K)
    (xb : ∀ x∈X,VerifiedReadBudget P (A x) Q)
    (yb : ∀ y∈Y,VerifiedReadBudget P (B y) Q)
    (zb : ∀ z∈Z,VerifiedReadBudget P (C z) Q) :
    ∃ ω∈outcomes P,(∀ x∈X,GoodRead P p δ ω (A x)) ∧
      (∀ y∈Y,GoodRead P p δ ω (B y)) ∧ (∀ z∈Z,GoodRead P p δ ω (C z)) := by
  let L := (X.map A ++ Y.map B) ++ Z.map C
  have all (t : List (RangedRead α)) (ht : t∈L) : VerifiedReadBudget P t Q := by
    simp only [L,List.mem_append,List.mem_map] at ht
    rcases ht with (⟨x,m,rfl⟩|⟨y,m,rfl⟩)|⟨z,m,rfl⟩
    · exact xb x m
    · exact yb y m
    · exact zb z m
  have sq t (m : t∈L) :
      (P.map fun a => p a*addressWidth t a*addressWidth t a).sum≤1/(Q:Rat) := by
    obtain ⟨W,_,bound,_,cost⟩ := all t m
    exact Rat.le_trans (raw_read_squared_credit P p t W (fun a aM => (law a aM).2)
      (fun a _ => bound a)) cost
  obtain ⟨ω,hω,hit⟩ := TerminalMoments.initial_sample_at_cutoff K 1 δ
    (by decide) δ0 Q big P p L scoreOf addressWidth nd law
    (by simpa only [L,List.length_append,List.length_map] using count)
    (fun t m a _ => by
      obtain ⟨W,_,bound,width,_⟩ := all t m
      exact ⟨read_score_spread t a,Rat.le_trans (bound a) width⟩) sq
  have pass t (m : t∈L) : GoodRead P p δ ω t := ⟨Rat.le_of_lt (hit t m).1,Rat.le_of_lt (hit t m).2⟩
  refine ⟨ω,hω,?_,?_,?_⟩
  · exact fun x m => pass _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨x,m,rfl⟩)))
  · exact fun y m => pass _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨y,m,rfl⟩)))
  · exact fun z m => pass _ (List.mem_append_right _ (List.mem_map.mpr ⟨z,m,rfl⟩))

end BHPT.AtomPrep.PinMerge
