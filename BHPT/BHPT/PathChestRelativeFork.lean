module
public import BHPT.PathChestRelativeStar

@[expose] public section

/-! Joint two-edge probes must be estimated in units of the *square*
of the reserve rate.  Merely using [0,1] for the second vacancy
would not suffice in later layers. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins Nibble
variable {b k t : Nat} {v : Data b} {u w : Site b} {x : Fin b}
  {c : Role} {L : List (Fin b)}
  {U : Pages b} {W : Volume b} {IO OI : Sheets b}

theorem thin_product {p q x y ε ρ : Rat} (r : ε ≤ ρ)
    (xu : Box x ρ) (yu : Box y ρ)
    (h : Small ε (p-x)) (g : Small ε (q-y)) :
    Small (3*ρ*ε) (p*q-x*y) := by
  have p1 : Box p (2*ρ) := by
    obtain ⟨l,u⟩ := xu
    have a := h.lo
    have b := h.hi
    exact ⟨by grind,by grind⟩
  have f := Box.mul p1 (show Box (q-y) ε from ⟨g.lo,g.hi⟩)
  have e := Box.mul (show Box (p-x) ε from ⟨h.lo,h.hi⟩) yu
  rw [show p*q-x*y=p*(q-y)+(p-x)*y by grind,show 3*ρ*ε=2*ρ*ε+ε*ρ by grind]
  exact Small.add ⟨f.1,f.2⟩ ⟨e.1,e.2⟩

theorem plan_box (u : Site b) (x : Fin b) (r : 0 ≤ v.ρ) :
    Box (planned v c u x) v.ρ := by
  unfold planned indicator Box
  split <;> constructor <;> grind

theorem relative_survey_fork (s : Split v) (a : Damped v k t IO OI U W)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1)
    (h : c ≠ u.1) (g : c ≠ w.1)
    (left : ∀ x ∈ L, Straddles v u x) (right : ∀ x ∈ L, Straddles v w x) :
    Small (mass L*(3*v.ρ*(v.ρ*levelGap k t)))
      (predicted (sheet s a.density) (fork v.E c u w L) -
        v.ρ*v.ρ*neighbours v.E c L [u,w]) := by
  rw [forecast_fork,←planned_fork,←sub_total]
  refine total_small ?_
  intro z hz
  exact thin_product (Rat.le_of_lt a.lower) (plan_box _ _ rate.1) (plan_box _ _ rate.1)
    (relative_straddle_read s a h (left z hz)) (relative_straddle_read s a g (right z hz))

theorem relative_restore_fork (s : Split v) (a : Damped v k t IO OI U W)
    {D : List (Trio b)} (v0 : Valid v.E) (r : Partial v D)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1)
    (h : c ≠ u.1) (g : c ≠ w.1)
    (left : ∀ x ∈ L, Straddles v u x) (right : ∀ x ∈ L, Straddles v w x) {ε : Rat}
    (out : Small ε (recorded D (fork v.E c u w L) -
      predicted (sheet s a.density) (fork v.E c u w L))) :
    Small (ε+mass L*(3*v.ρ*(v.ρ*levelGap k t)))
      (neighbours (residual v.E D) c L [u,w] -
        v.ρ*v.ρ*neighbours v.E c L [u,w]) := by
  rw [read_fork v0 r.valid h g] at out
  exact join_small out (relative_survey_fork s a rate h g left right)

end BHPT.PathCase.Engine.Round
