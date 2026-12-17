module
public import BHPT.PathChestCrossRead

@[expose] public section

/-! Native stars and forks expose the exact missing-edge counts
and common-neighbour counts in the actual residual graph. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins
variable {b k t : Nat} {v : Data b} {D : List (Trio b)} {E : ArcStock b}
  {c : Role} {u w : Site b} {L : List (Fin b)}
  {U : Pages b} {W : Volume b} {IO OI : Sheets b}

theorem times_event (p q : Bool) : indicator p*indicator q = indicator (p && q) := by
  cases p <;> cases q <;> unfold indicator <;> grind

def neighbours (E : ArcStock b) (c : Role) (L : List (Fin b)) (J : List (Site b)) :=
  (L.countP (canSee E c J) : Rat)

theorem read_star (val : Valid E) (ok : Valid (residual E D))
    (h : c ≠ u.1) (L : List (Fin b)) :
    recorded D (star E c u L) = neighbours (residual E D) c L [u] := by
  unfold neighbours
  rw [←sum_events]
  simp only [recorded,total,star,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one,wire_read val ok h,canSee,List.all_cons,
    List.all_nil,Bool.and_true]

theorem read_fork (val : Valid E) (ok : Valid (residual E D))
    (h : c ≠ u.1) (g : c ≠ w.1) (L : List (Fin b)) :
    recorded D (fork E c u w L) = neighbours (residual E D) c L [u,w] := by
  unfold neighbours
  rw [←sum_events]
  simp only [recorded,total,fork,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one,wire_read val ok h,wire_read val ok g,canSee,
    List.all_cons,List.all_nil,Bool.and_true,times_event]

theorem forecast_star (v : Data b) (c : Role) (u : Site b) (L : List (Fin b)) (B : Book b) :
    predicted B (star v.E c u L) = total L (exposure v B c u) := by
  simp only [predicted,total,star,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one]
  rfl

theorem forecast_fork (v : Data b) (c : Role) (u w : Site b) (L : List (Fin b)) (B : Book b) :
    predicted B (fork v.E c u w L) =
    total L (fun x => exposure v B c u x * exposure v B c w x) := by
  simp only [predicted,total,fork,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Rat.mul_one,exposure]

theorem planned_star (v : Data b) (c : Role) (u : Site b) (L : List (Fin b)) :
    total L (planned v c u) = v.ρ*neighbours v.E c L [u] := by
  unfold planned
  rw [mul_total,neighbours,←sum_events]
  simp only [total,canSee,List.all_cons,List.all_nil,Bool.and_true]

theorem planned_fork (v : Data b) (c : Role) (u w : Site b) (L : List (Fin b)) :
    total L (fun x => planned v c u x * planned v c w x) =
      v.ρ*v.ρ*neighbours v.E c L [u,w] := by
  rw [neighbours,←sum_events]
  change _ = v.ρ*v.ρ*total L (fun x => indicator (canSee v.E c [u,w] x))
  rw [←mul_total]
  apply total_eq
  intro x _
  simp only [planned,canSee,List.all_cons,List.all_nil,Bool.and_true,←times_event]
  grind

theorem survey_star (s : Split v) (a : Panel v k t IO OI U W)
    (h : c ≠ u.1) (cross : ∀ x ∈ L, Straddles v u x) :
    Small (mass L*levelGap k t)
      (predicted (sheet s a.density) (star v.E c u L) - v.ρ*neighbours v.E c L [u]) := by
  rw [forecast_star,←planned_star,←sub_total]
  exact total_small fun _ hx => straddle_read s a h (cross _ hx)

theorem survey_outer (s : Split v) (a : Panel v k t IO OI U W)
    (hu : u.2 ∈ v.O) (sub : L ⊆ v.O) :
    predicted (sheet s a.density) (star v.E c u L) = 0 := by
  rw [forecast_star]
  exact total_zero fun _ hx => vacancy_external s a hu (sub hx)

end BHPT.PathCase.Engine.Round
