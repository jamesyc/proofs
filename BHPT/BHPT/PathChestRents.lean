module
public import BHPT.PathChestBridgeExposure

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

def monitors (v : Data b) : List (Watch b) :=
  grid (sites v.O) (grid [true,false] v.I)

theorem monitor_iff {t : Watch b} : t ∈ monitors v ↔ t.1 ∈ sites v.O ∧ t.2.2 ∈ v.I := by
  rw [monitors,grid_mem,grid_mem]
  cases h : t.2.1 <;> simp

theorem monitor_length (v : Data b) :
    (monitors v).length = 6*v.O.length*v.I.length := by
  rw [monitors,grid_size,grid_size,site_size,show [true,false].length=2 from rfl]
  grind

def dualCost (v : Data b) (ε g : Rat) :=
  whole (v.ρ*v.ρ*mass v.I+(ε+mass v.I*(2*g)))
def fanCost (v : Data b) (ε g : Rat) := whole (v.ρ*mass v.O+(ε+mass v.O*g))

theorem fee_limit (q : Cleared v D ε Y) (s : Split v)
    (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) {t : Watch b}
    (ht : t ∈ monitors v) (n : Nat) :
    SmallCore.mass (sites v.O) (rent Y v.I n t) ≤ n + dualCost v ε g*fanCost v ε g := by
  have h := monitor_iff.mp ht
  let test := fun u => u == t.1
  let live := relevant Y v.I t
  have step : SmallCore.mass (sites v.O) (rent Y v.I n t) ≤ SmallCore.mass (sites v.O)
      (fun u => n*(if test u then 1 else 0) + dualCost v ε g*(if live u then 1 else 0)) := by
    apply DegreeLedger.sum_map_le
    intro u hu
    unfold rent
    by_cases same : u = t.1
    · simp [same,test]
    · by_cases act : relevant Y v.I t u
      · have matchRole := (of_decide_eq_true act).1
        have l : (shared Y v.I (!t.2.1) u t.1).length ≤ dualCost v ε g :=
          Rat.natCast_le_natCast.mp (Rat.le_trans
            (common_upper a q rate hu h.1 matchRole same _) (ceil_above _))
        simp [same,test,live,act,l]
      · simp [same,test,live,act]
  rw [SmallCore.mass_add,SmallCore.mass_scale,SmallCore.mass_scale,
    ←Rect.as_mass,←Rect.as_mass] at step
  have mono : (sites v.O).countP live ≤ fanCost v ε g :=
    Rat.natCast_le_natCast.mp (Rat.le_trans (relevant_upper a s q rate t h.2) (ceil_above _))
  have one : (sites v.O).countP test = 1 := by
    rw [show test = (· == t.1) by rfl,←List.count_eq_countP]
    exact (site_nd (List.nodup_append.mp s.simple).2.1).count_of_mem h.1
  rw [one,Nat.mul_one] at step
  exact Nat.le_trans step (Nat.add_le_add_left (Nat.mul_le_mul_left _ mono) _)

end BHPT.PathCase.Engine.Clear
