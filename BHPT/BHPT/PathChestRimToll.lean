module
public import BHPT.PathChestRimHinges

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

theorem remote {e : Rim b} {r : Bool} (mixed : e.1.2 ∈ L ∨ e.2.2 ∈ L)
    (outside : (source r e).2 ∉ L) : (source (!r) e).2 ∈ L := by
  cases r
  · exact mixed.resolve_right outside
  · exact mixed.resolve_left outside

theorem toll_sub (q : Cleared v D ε Y) (s : Split v)
    (hx : x ∈ sites v.I) (r : Bool) :
    mass (fan (hooks Y (sites v.O)) r x) ≤ Round.neighbours Y (sector r x) v.O [x] := by
  let key := fun e : Rim b => (source (!r) e).2
  have simple := hooks_simple q (site_nd (List.nodup_append.mp s.simple).2.1)
    (List.Subset.refl _)
  have nd : ((fan (hooks Y (sites v.O)) r x).map key).Nodup := by
    refine nodup_key (simple.filter _) ?_
    intro e he f hf eq
    have p := fan_mem.mp he
    have t := fan_mem.mp hf
    exact other_label (q.valid _ (hooks_mem.mp p.1).1) (q.valid _ (hooks_mem.mp t.1).1)
      (p.2.trans t.2.symm) eq
  apply Rat.natCast_le_natCast.mpr
  rw [List.countP_eq_length_filter,←List.length_map (f:=key)]
  apply nd.length_le_of_subset
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have p := fan_mem.mp he
  have t := hooks_mem.mp p.1
  have k : (sector r x,key e) = source (!r) e :=
    Prod.ext (by rw [other_role (q.valid _ t.1),p.2]) rfl
  have n : (source r e).2 ∉ v.O := by rw [p.2]; exact fun h => s.not_inner h (at_site.mp hx)
  refine List.mem_filter.mpr ⟨remote t.2 n,?_⟩
  simp only [canSee,List.all_cons,List.all_nil,Bool.and_true]
  rw [k,←p.2]
  exact along t.1 r

theorem toll (q : Cleared v D ε Y) (s : Split v) (a : Sweep v Z ε g D)
    (rate : 0 ≤ v.ρ) (hx : x ∈ sites v.I) (r : Bool)
    (cost : billed (hooks Y (sites v.O)) R) :
    mass (fan R r x) ≤ v.ρ * mass v.O + (ε+mass v.O*g) := by
  have h : x ∈ sites (domain v) := at_site.mpr (List.mem_append_left _ (at_site.mp hx))
  refine Rat.le_trans (Rat.natCast_le_natCast.mpr (cost r x))
    (Rat.le_trans (toll_sub q s hx _) (Rat.le_trans (neighbours_mono q.sub _ _ _) ?_))
  exact a.lone rate (opposite_side (!r) x) h (right_sample v Z)
    (fun _ hz => .inr ⟨hz,at_site.mp hx⟩)

def incident (B : ArcStock b) (u : Site b) :=
  fan B true u ++ fan B false u

theorem incident_mem {e : Rim b} :
    e ∈ incident Y x ↔ e ∈ Y ∧ (e.1=x ∨ e.2=x) := hinge_mem

theorem two_tolls (q : Cleared v D ε Y) (s : Split v) (a : Sweep v Z ε g D)
    (rate : 0 ≤ v.ρ) (hx : x ∈ sites v.I) (cost : billed (hooks Y (sites v.O)) R) :
    mass (incident R x) ≤ 2*(v.ρ * mass v.O + (ε+mass v.O*g)) := by
  have l := toll q s a rate hx true cost
  have r := toll q s a rate hx false cost
  rw [incident,rat_append];grind

end BHPT.PathCase.Engine.Clear
