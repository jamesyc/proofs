module
public import BHPT.PathChestFlanks

@[expose] public section

/-! The value of a crossing observation is the prescribed free
margin in its correct orientation, with no accumulated error
from other vertices or from the inner graph. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins
variable {b k t : Nat} {v : Data b} {x : Fin b} {c : Role} {u w : Site b}
  {U : Pages b} {W : Volume b} {IO OI : Sheets b}

theorem vacancy_io (s : Split v) (a : Panel v k t IO OI U W)
    {y} (hx : x ∈ v.I) (hy : y ∈ v.O) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a.density) = IO c x y := by
  rw [vacant_eq s a.density (List.mem_append_left _ hx) (List.mem_append_right _ hy),
    full_io s a.density c hx hy]
  grind

theorem vacancy_oi (s : Split v) (a : Panel v k t IO OI U W)
    {y} (hx : x ∈ v.O) (hy : y ∈ v.I) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a.density) = OI c x y := by
  rw [vacant_eq s a.density (List.mem_append_right _ hx) (List.mem_append_left _ hy),
    full_oi s a.density c hx hy]
  grind

theorem vacancy_oo (s : Split v) (a : Panel v k t IO OI U W)
    {y} (hx : x ∈ v.O) (hy : y ∈ v.O) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a.density) = 0 := by
  rw [vacant_eq s a.density (List.mem_append_right _ hx) (List.mem_append_right _ hy),
    full_oo s a.density c hx hy]
  grind

def exposure (v : Data b) (B : Book b) (c : Role) (u : Site b) (x : Fin b) :=
  (hole v.E (port c u x)).forecast B

def planned (v : Data b) (c : Role) (u : Site b) (x : Fin b) :=
  v.ρ*indicator (linked v.E (c,x) u)

def Straddles (v : Data b) (u : Site b) (x : Fin b) :=
  x ∈ v.I ∧ u.2 ∈ v.O ∨ x ∈ v.O ∧ u.2 ∈ v.I

theorem straddle_read (s : Split v) (a : Panel v k t IO OI U W)
    (ne : c ≠ u.1) (r : Straddles v u x) :
    Small (levelGap k t) (exposure v (sheet s a.density) c u x - planned v c u x) := by
  unfold exposure port planned
  split
  · next e =>
      have same : (c.next,u.2) = u := by rw [e]
      rcases r with ⟨h,g⟩|⟨h,g⟩
      · rw [vacancy_io s a h g,←same]
        exact (a.crossing.first c).band _ h _ g
      · rw [vacancy_oi s a h g,←same]
        exact (a.crossing.second c).band _ h _ g
  · next p =>
      have same := opposite ne p
      rw [symm_link]
      rcases r with ⟨h,g⟩|⟨h,g⟩
      · rw [vacancy_oi s a g h,←same]
        exact (a.crossing.second u.1).band _ g _ h
      · rw [vacancy_io s a g h,←same]
        exact (a.crossing.first u.1).band _ g _ h

theorem vacancy_external (s : Split v) (a : Panel v k t IO OI U W)
    (hu : u.2 ∈ v.O) (hx : x ∈ v.O) :
    exposure v (sheet s a.density) c u x = 0 := by
  unfold exposure port
  split
  · exact vacancy_oo s a hx hu c
  · exact vacancy_oo s a hu hx _

theorem forecast_range (B : Book b) (cap : ∀ x, Nibble.rowStock (Nibble.initial B.net) x
    B.price ≤ 1) (q : Cue b) (h : q.edge ∈ board B.M) : q.forecast B ≤ 1 :=
  (Cue.unit_box B cap q h).2.1.2

end BHPT.PathCase.Engine.Round
