module
public import BHPT.PathChestFrozenInputs

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat}

structure Variation (f d : Literal b j → Rat) (cost : Rat) : Prop where
  from_unit : ∀ l, 0 ≤ f l ∧ f l ≤ 1
  into_unit : ∀ l, 0 ≤ d l ∧ d l ≤ 1
  step : ∀ l, Near (f l*b) (d l*b) cost

theorem unit_variation (s : UnitRates L G p g) (h : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) :
    Variation (sourcePrice (j:=j) L G δ) (targetPrice p δ) (room g) := by
  constructor
  · intro l
    cases l with
    | side x => exact s.sides x.plus
    | cross => exact s.one
    | mask _ v => cases v; exact h .x;exact h .y
    | task => exact h .z
  · intro l
    have z := s.small
    cases l with
    | side => exact ⟨by change 0 ≤ 2*p;grind only,z.2⟩
    | cross => exact ⟨z.1,by change p ≤ 1;grind only⟩
    | mask _ v => cases v; exact h .x;exact h .y
    | task => exact h .z
  · intro l
    cases l with
    | side x => exact s.side x.plus
    | cross => exact s.cross
    | mask _ v => cases v <;> exact (Near.refl _).grow (room0 _)
    | task => exact (Near.refl _).grow (room0 _)

theorem predict_unit {d : Literal b j → Rat} (u : ∀ l, 0 ≤ d l ∧ d l ≤ 1)
    (w : List (Literal b j)) : 0 ≤ predict d w ∧ predict d w ≤ b := by
  induction w with
  | nil => exact ⟨Rat.natCast_nonneg,Rat.le_refl⟩
  | cons l w h =>
    unfold predict
    refine ⟨Rat.mul_nonneg (u l).1 h.1,?_⟩
    have hi := rt (u l).2 h.1
    rw [Rat.one_mul] at hi
    exact Rat.le_trans hi h.2

theorem bound_small_product {x y u m z : Rat} (cap : Near (x*z) (y*z) m)
    (nz : 0 < z) (m0 : 0 ≤ m) (u0 : 0 ≤ u) (uz : u ≤ z) :
    Near (x*u) (y*u) m := by
  have t := cap.scale u0
  have q := rt uz m0
  have l := t.up
  have r := t.down
  constructor <;> apply Rat.le_of_mul_le_mul_right _ nz <;> grind only

end BHPT.PathCase.StageG
