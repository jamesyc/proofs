module
public import BHPT.PathChestStarCounts

@[expose] public section

/-! Two edge vacancies are tested as a product in the same
matching, not by a post hoc independence claim. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins Nibble
variable {b k t : Nat} {v : Data b} {u w : Site b} {x : Fin b}
  {c : Role} {L : List (Fin b)}
  {U : Pages b} {W : Volume b} {IO OI : Sheets b}

theorem two_factor {p q x y d : Rat} (p1 : Box p 1) (q1 : Box y 1)
    (h : Small d (p-x)) (g : Small d (q-y)) :
    Small (2*d) (p*q-x*y) := by
  have f := Box.mul p1 (show Box (q-y) d from ⟨g.lo,g.hi⟩)
  have e := Box.mul (show Box (p-x) d from ⟨h.lo,h.hi⟩) q1
  rw [Rat.one_mul] at f
  rw [Rat.mul_one] at e
  have eq : p*q-x*y = p*(q-y)+(p-x)*y := by grind
  rw [eq,show 2*d=d+d by grind]
  exact Small.add ⟨f.1,f.2⟩ ⟨e.1,e.2⟩

theorem crossing_inside (r : Straddles v u x) :
    x ∈ v.I ++ v.O ∧ u ∈ sites (v.I ++ v.O) := by
  rw [at_site,List.mem_append,List.mem_append]
  unfold Straddles at r
  grind

theorem survey_fork (s : Split v) (a : Panel v k t IO OI U W)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1)
    (h : c ≠ u.1) (g : c ≠ w.1)
    (left : ∀ x ∈ L, Straddles v u x) (right : ∀ x ∈ L, Straddles v w x) :
    Small (mass L*(2*levelGap k t))
      (predicted (sheet s a.density) (fork v.E c u w L) -
        v.ρ*v.ρ*neighbours v.E c L [u,w]) := by
  rw [forecast_fork,←planned_fork,←sub_total]
  refine total_small ?_
  intro z hz
  apply two_factor _ _ (straddle_read s a h (left z hz)) (straddle_read s a g (right z hz))
  · have p := crossing_inside (left z hz)
    exact (Cue.unit_box (sheet s a.density) (panel_rows s a)
      (hole v.E (port c u z)) (wire_mem p.2 p.1)).2.1
  · unfold planned indicator Box
    rcases rate with ⟨m,n⟩
    split <;> constructor <;> grind

theorem join_small {x y z d e : Rat} (a : Small d (x-y)) (b : Small e (y-z)) :
    Small (d+e) (x-z) := by
  rw [show x-z=x-y+(y-z) by grind]
  exact a.add b

theorem restore_star (s : Split v) (a : Panel v k t IO OI U W)
    {D : List (Trio b)} (v0 : Valid v.E) (r : Partial v D)
    (h : c ≠ u.1) (cross : ∀ x ∈ L, Straddles v u x) {ε : Rat}
    (out : Small ε (recorded D (star v.E c u L) -
      predicted (sheet s a.density) (star v.E c u L))) :
    Small (ε+mass L*levelGap k t)
      (neighbours (residual v.E D) c L [u] - v.ρ*neighbours v.E c L [u]) := by
  rw [read_star v0 r.valid h] at out
  exact join_small out (survey_star s a h cross)

theorem restore_fork (s : Split v) (a : Panel v k t IO OI U W)
    {D : List (Trio b)} (v0 : Valid v.E) (r : Partial v D)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1)
    (h : c ≠ u.1) (g : c ≠ w.1)
    (left : ∀ x ∈ L, Straddles v u x) (right : ∀ x ∈ L, Straddles v w x) {ε : Rat}
    (out : Small ε (recorded D (fork v.E c u w L) -
      predicted (sheet s a.density) (fork v.E c u w L))) :
    Small (ε+mass L*(2*levelGap k t))
      (neighbours (residual v.E D) c L [u,w] -
        v.ρ*v.ρ*neighbours v.E c L [u,w]) := by
  rw [read_fork v0 r.valid h g] at out
  exact join_small out (survey_fork s a rate h g left right)

end BHPT.PathCase.Engine.Round
