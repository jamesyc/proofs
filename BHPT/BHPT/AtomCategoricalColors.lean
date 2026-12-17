module
public import BHPT.CategoricalCoins
public import BHPT.BinaryCounts

@[expose] public section

namespace BHPT.Coins

open Binary Nibble
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem expectation_on_reads (p : α→Rat) (A L : List α) (ndA : A.Nodup) (ndL : L.Nodup)
    (sub : A ⊆ L) (F : (α→Bool)→Rat) (reads : Reads A F) :
    expectation p L F=expectation p A F := by
  have e := complement_partition ndL ndA sub
  rw [←expectation_perm p e (e.nodup_iff.mpr ndL) F,expectation_overlay]
  have h (ω σ : α→Bool) : F (overlay A ω σ)=F ω :=
    reads _ _ (fun a ha => ite_eq_left ha)
  simp only [h,exp_const]

theorem expectation_embed (L : List α) (toB : α→β) (q : β→Rat)
    (inj : ∀ {x y},toB x=toB y→x=y) (F : (α→Bool)→Rat) :
    expectation q (L.map toB) (fun ω => F (ω ∘ toB))=
      expectation (q ∘ toB) L F := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih =>
    have p (b : Bool) (ω : β→Bool) : (put ω (toB a) b) ∘ toB=put (ω ∘ toB) a b := by
      funext x
      simp only [Function.comp_def,put]
      by_cases e : x=a
      · subst x; simp
      · have h : toB x≠toB a := fun q => e (inj q)
        simp only [ite_eq_right e,ite_eq_right h]
    simp only [List.map_cons,expectation,p]
    rw [ih (fun ω => F (put ω a false)),ih (fun ω => F (put ω a true))]
    rfl

end BHPT.Coins

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {c : Nat}

def ColorStock.positivePalette (B : ColorStock c) : List (Option (Fin c)) :=
  (ColorStock.alphabet c).filter fun j => decide (0<B.full j)

theorem ColorStock.palette_total (B : ColorStock c) : stickMass B.positivePalette B.full=1 := by
  have h := color_lottery_valid B
  unfold stickMass ColorStock.positivePalette
  rw [sum_filter_as_ite]
  have q (x : Option (Fin c)) (_ : x∈ColorStock.alphabet c) :
      (if decide (0<B.full x) then B.full x else 0)=B.full x := by
    by_cases p : 0<B.full x
    · simp only [p,decide_true,ite_true]
    · have r := h.1 x
      simp only [p,decide_false,Bool.false_eq_true,ite_false]
      grind
  exact (congrArg List.sum (List.map_congr_left q)).trans h.2

/-- The pre-paid protected color is deterministic, and an occupied
port is uncolored. Otherwise use a real clock at each positive
palette entry. No zero-probability clock outcome can choose an
inadmissible zero-weight color because it is absent from the list. -/
def ColorStock.finiteChoice (B : ColorStock c) (s : VacancyState) (ω : Option (Fin c)→Bool) :
    Option (Fin c) :=
  if s.protectedBit then some B.terminal else
    if s.vacant then (stickChoice ω B.positivePalette).join else none

def ColorStock.finiteTag (B : ColorStock c) (s : VacancyState) (a : Fin c)
    (ω : Option (Fin c)→Bool) : Rat :=
  indicator (decide (B.finiteChoice s ω=some a))

theorem ColorStock.finite_tag_reads (B : ColorStock c) (s : VacancyState) (a : Fin c) :
    Reads B.positivePalette (B.finiteTag s a) := by
  intro ω σ same
  unfold ColorStock.finiteTag ColorStock.finiteChoice
  rw [stick_choice_reads _ same]

theorem ColorStock.finite_tag_mean (B : ColorStock c) (s : VacancyState) (a : Fin c) :
    expectation (stickProb B.full B.positivePalette) B.positivePalette (B.finiteTag s a)=
      B.byState s (some a) := by
  unfold ColorStock.finiteTag ColorStock.finiteChoice ColorStock.byState
  split
  · simp only [exp_const,Option.some.injEq]
    by_cases eq : a=B.terminal <;> simp [indicator,eq,Eq.comm]
  · split
    · have e : (fun ω => indicator (decide ((stickChoice ω B.positivePalette).join=some a)))=
          fun ω => indicator (decide (stickChoice ω B.positivePalette=some (some a))) := by
        funext ω
        cases stickChoice ω B.positivePalette <;> simp [Option.join]
      rw [e]
      have P := stick_choice_mean B.positivePalette ((color_alphabet_nodup c).filter _) B.full
        (fun x _ => (color_lottery_valid B).1 x) (some a)
      rw [B.palette_total,Rat.one_mul] at P
      change _=B.full (some a)
      rw [P]
      by_cases yes : some a∈B.positivePalette
      · rw [ite_eq_left yes]
      · rw [ite_eq_right yes]
        have b := (color_lottery_valid B).1 (some a)
        have n : ¬0<B.full (some a) := fun h => yes (List.mem_filter.mpr ⟨color_alphabet_mem _,decide_eq_true h⟩)
        grind
    · simp only [exp_const]
      rfl

end BHPT.AtomPrep
