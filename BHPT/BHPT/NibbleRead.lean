module
public import BHPT.NibbleSurvivalEstimate
public import BHPT.CoinTests

@[expose] public section

namespace BHPT.Nibble

open Coins
variable {v m : Nat} {G : Hypergraph v m}

def readSites (G : Hypergraph v m) : Address v m→List (Fin v)
  | .inl e => G.support e
  | .inr x => [x]

theorem remaining_unchanged (S : State G) (a : Address v m)
    (ω₀ ω₁ : Address v m→Bool)
    (agreement : ∀ z, z≠a → ω₀ z=ω₁ z)
    {x : Fin v} (away : x∉readSites G a) :
    remaining S (fun e => ω₀ (.inl e)) (fun y => ω₀ (.inr y)) x =
      remaining S (fun e => ω₁ (.inl e)) (fun y => ω₁ (.inr y)) x := by
  change (S.active x && (!swept S (fun e => ω₀ (.inl e)) x && !ω₀ (.inr x))) =
    (S.active x && (!swept S (fun e => ω₁ (.inl e)) x && !ω₁ (.inr x)))
  have drop_agrees : ω₀ (.inr x)=ω₁ (.inr x) := by
    apply agreement
    intro h
    subst a
    exact away (List.mem_singleton.mpr rfl)
  rw [drop_agrees]
  have swept_agrees :
      swept S (fun e => ω₀ (.inl e)) x = swept S (fun e => ω₁ (.inl e)) x := by
    unfold swept
    apply List.any_congr rfl
    intro e
    by_cases eq : Sum.inl e=a
    · subst a
      have h : ¬x∈G.support e := away
      simp [h]
    · have h := agreement (Sum.inl e) eq
      simp only [proposed,h]
  rw [swept_agrees]

theorem joint_read_unchanged (S : State G) (X : List (Fin v)) (a : Address v m)
    (ω₀ ω₁ : Address v m→Bool)
    (agreement : ∀ z, z≠a → ω₀ z=ω₁ z)
    (away : ∀ x∈X, x∉readSites G a) :
    X.all (remaining S (fun e => ω₀ (.inl e)) (fun y => ω₀ (.inr y))) =
      X.all (remaining S (fun e => ω₁ (.inl e)) (fun y => ω₁ (.inr y))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h x hx
  · rw [← remaining_unchanged S a ω₀ ω₁ agreement (away x hx)]
    exact h x hx
  · rw [remaining_unchanged S a ω₀ ω₁ agreement (away x hx)]
    exact h x hx

abbrev SurvivalTerm (v : Nat) := List (Fin v)×Rat

def survivalScore (S : State G) (T : List (SurvivalTerm v)) (ω : Address v m→Bool) : Rat :=
  (T.map fun a => a.2*indicator (a.1.all (remaining S (fun e => ω (.inl e)) (fun y => ω (.inr y))))).sum

def reads (G : Hypergraph v m) (a : Address v m) (t : SurvivalTerm v) : Bool :=
  t.1.any fun x => decide (x∈readSites G a)

def survivalWidth (G : Hypergraph v m) (T : List (SurvivalTerm v)) (a : Address v m) : Rat :=
  (T.map fun t => if reads G a t then t.2.abs else 0).sum

/-- A single raw mark can only change a survival-observable contribution
through vertices on its support; a drop bit touches just its own host. -/
theorem survival_width (S : State G) (T : List (SurvivalTerm v)) (a : Address v m) :
    HasWidth (survivalScore S T) a (survivalWidth G T a) := by
  intro ω
  let ω₀ := put ω a false
  let ω₁ := put ω a true
  have agree z (ne : z≠a) : ω₀ z=ω₁ z :=
    (put_other false ne).trans (put_other true ne).symm
  let F (t : SurvivalTerm v) (ξ : Address v m→Bool) :=
    t.2*indicator (t.1.all (remaining S (fun e => ξ (.inl e)) (fun y => ξ (.inr y))))
  have term (t : SurvivalTerm v) :
      F t ω₁ ≤ F t ω₀+(if reads G a t then t.2.abs else 0) ∧
      F t ω₀ ≤ F t ω₁+(if reads G a t then t.2.abs else 0) := by
    by_cases h : reads G a t=true
    · rw [ite_eq_left h]
      have pos : 0≤t.2.abs := Rat.abs_nonneg
      have lo : -t.2.abs≤t.2 := by
        by_cases t0 : 0≤t.2
        · rw [Rat.abs_of_nonneg t0]; grind
        · rw [Rat.abs_of_nonpos (by grind)]; grind
      have hi : t.2≤t.2.abs := by
        by_cases t0 : 0≤t.2
        · rw [Rat.abs_of_nonneg t0]
          exact Rat.le_refl
        · rw [Rat.abs_of_nonpos (by grind)]; grind
      unfold F
      cases t.1.all (remaining S (fun e => ω₀ (.inl e)) (fun y => ω₀ (.inr y))) <;>
        cases t.1.all (remaining S (fun e => ω₁ (.inl e)) (fun y => ω₁ (.inr y))) <;>
        simp [indicator] <;> grind
    · rw [ite_eq_right h]
      have away x (hx : x∈t.1) : x∉readSites G a := fun hit =>
        h (List.any_eq_true.mpr ⟨x,hx,decide_eq_true hit⟩)
      have same := joint_read_unchanged S t.1 a ω₀ ω₁ agree away
      unfold F
      simp only [same,Rat.add_zero]
      exact ⟨Rat.le_refl,Rat.le_refl⟩
  have ext (P : List (SurvivalTerm v)) :
      (P.map fun t => F t ω₁).sum ≤ (P.map fun t => F t ω₀).sum+survivalWidth G P a ∧
      (P.map fun t => F t ω₀).sum ≤ (P.map fun t => F t ω₁).sum+survivalWidth G P a := by
    induction P with
    | nil =>
      change (0:Rat)≤0+0 ∧ (0:Rat)≤0+0
      grind
    | cons t P ih =>
      have h := term t
      obtain ⟨u,v⟩ := ih
      simp only [survivalWidth,List.map_cons,List.sum_cons] at *
      exact ⟨by grind,by grind⟩
  exact ext T

end BHPT.Nibble
