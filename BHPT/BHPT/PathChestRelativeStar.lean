module
public import BHPT.PathChestRelativeBooking

@[expose] public section

/-! The absolute error in each vacancy observation scales by the
thin reserve rate, including the restricted sample on deeper sites. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins
variable {b k t : Nat} {v : Data b} {x : Fin b} {c : Role} {u w : Site b}
  {U : Pages b} {W : Volume b} {IO OI : Sheets b}
  {L : List (Fin b)}

theorem relative_vacancy_io (s : Split v) (a : Damped v k t IO OI U W)
    {y} (hx : x ∈ v.I) (hy : y ∈ v.O) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a.density) = IO c x y := by
  rw [vacant_eq s a.density (List.mem_append_left _ hx) (List.mem_append_right _ hy),
    full_io s a.density c hx hy]
  grind

theorem relative_vacancy_oi (s : Split v) (a : Damped v k t IO OI U W)
    {y} (hx : x ∈ v.O) (hy : y ∈ v.I) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a.density) = OI c x y := by
  rw [vacant_eq s a.density (List.mem_append_right _ hx) (List.mem_append_left _ hy),
    full_oi s a.density c hx hy]
  grind

theorem relative_vacancy_oo (s : Split v) (a : Damped v k t IO OI U W)
    {y} (hx : x ∈ v.O) (hy : y ∈ v.O) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a.density) = 0 := by
  rw [vacant_eq s a.density (List.mem_append_right _ hx) (List.mem_append_right _ hy),
    full_oo s a.density c hx hy]
  grind

theorem relative_straddle_read (s : Split v) (a : Damped v k t IO OI U W)
    (ne : c ≠ u.1) (r : Straddles v u x) :
    Small ((v.ρ*levelGap k t)) (exposure v (sheet s a.density) c u x - planned v c u x) := by
  unfold exposure port planned
  split
  · next e =>
      have same : (c.next,u.2) = u := by rw [e]
      rcases r with ⟨h,g⟩|⟨h,g⟩
      · rw [relative_vacancy_io s a h g,←same]
        exact (a.crossing.first c).band _ h _ g
      · rw [relative_vacancy_oi s a h g,←same]
        exact (a.crossing.second c).band _ h _ g
  · next p =>
      have same := opposite ne p
      rw [symm_link]
      rcases r with ⟨h,g⟩|⟨h,g⟩
      · rw [relative_vacancy_oi s a g h,←same]
        exact (a.crossing.second u.1).band _ g _ h
      · rw [relative_vacancy_io s a g h,←same]
        exact (a.crossing.first u.1).band _ g _ h

theorem relative_vacancy_external (s : Split v) (a : Damped v k t IO OI U W)
    (hu : u.2 ∈ v.O) (hx : x ∈ v.O) :
    exposure v (sheet s a.density) c u x = 0 := by
  unfold exposure port
  split
  · exact relative_vacancy_oo s a hx hu c
  · exact relative_vacancy_oo s a hu hx _

theorem relative_survey_star (s : Split v) (a : Damped v k t IO OI U W)
    (h : c ≠ u.1) (cross : ∀ x ∈ L, Straddles v u x) :
    Small (mass L*(v.ρ*levelGap k t))
      (predicted (sheet s a.density) (star v.E c u L) - v.ρ*neighbours v.E c L [u]) := by
  rw [forecast_star,←planned_star,←sub_total]
  exact total_small fun _ hx => relative_straddle_read s a h (cross _ hx)

theorem relative_survey_outer (s : Split v) (a : Damped v k t IO OI U W)
    (hu : u.2 ∈ v.O) (sub : L ⊆ v.O) :
    predicted (sheet s a.density) (star v.E c u L) = 0 := by
  rw [forecast_star]
  exact total_zero fun _ hx => relative_vacancy_external s a hu (sub hx)
theorem relative_restore_star (s : Split v) (a : Damped v k t IO OI U W)
    {D : List (Trio b)} (v0 : Valid v.E) (r : Partial v D)
    (h : c ≠ u.1) (cross : ∀ x ∈ L, Straddles v u x) {ε : Rat}
    (out : Small ε (recorded D (star v.E c u L) -
      predicted (sheet s a.density) (star v.E c u L))) :
    Small (ε+mass L*(v.ρ*levelGap k t))
      (neighbours (residual v.E D) c L [u] - v.ρ*neighbours v.E c L [u]) := by
  rw [read_star v0 r.valid h] at out
  exact join_small out (relative_survey_star s a h cross)


end BHPT.PathCase.Engine.Round
