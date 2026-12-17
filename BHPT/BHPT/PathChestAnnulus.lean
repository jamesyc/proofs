module
public import BHPT.PathChestPredictions

@[expose] public section

/-! Directed annulus: encode an outer-outer edge by the unique
free choice of its missing colour.  Before choosing any triangles
we count, from the residual graph itself, all possible obstructions
at each end. -/
namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O : List (Fin b)} {E : ArcStock b} {v : Data b}

abbrev Rim (b : Nat) := Dart (Site b)
abbrev Chip (b : Nat) := Rim b × Fin b

def outer (O : List (Fin b)) (e : Rim b) := e.1.2 ∈ O ∧ e.2.2 ∈ O

def rim (O : List (Fin b)) (E : ArcStock b) :=
  E.filter fun e => decide (e.1.2 ∈ O ∧ e.2.2 ∈ O)

theorem rim_iff {e : Rim b} : e ∈ rim O E ↔ e ∈ E ∧ outer O e := by
  simp [rim,outer]

def source (r : Bool) (e : Rim b) := if r then e.1 else e.2

def sector (r : Bool) (u : Site b) := if r then u.1.next else u.1.prev

theorem opposite_side (r : Bool) (u : Site b) : sector r u ≠ u.1 := by
  cases r
  · exact u.1.no_reverse
  · exact u.1.neq

theorem other_role {e : Rim b} (p : ordered e) (r : Bool) :
    (source (!r) e).1 = sector r (source r e) := by
  cases r
  · change e.1.1 = e.2.1.prev
    rw [←p.1,Role.next_prev]
  · exact p.1.symm

theorem other_outer {e : Rim b} (p : outer O e) (r : Bool) : (source r e).2 ∈ O := by
  cases r
  · exact p.2
  · exact p.1

theorem other_label {e f : Rim b} (p : ordered e) (q : ordered f)
    {r : Bool} (h : source r e = source r f)
    (k : (source (!r) e).2 = (source (!r) f).2) : e = f := by
  have eq : source (!r) e = source (!r) f :=
    Prod.ext (by rw [other_role p,other_role q,h]) k
  cases r
  · exact Prod.ext eq h
  · exact Prod.ext h eq

def fan (A : ArcStock b) (r : Bool) (u : Site b) :=
  A.filter (fun e => decide (source r e = u))

theorem fan_mem {A : ArcStock b} {e : Rim b} {r u} :
    e ∈ fan A r u ↔ e ∈ A ∧ source r e = u := by simp [fan]

theorem along {e : Rim b} (h : e ∈ E) (r : Bool) :
    linked E (source (!r) e) (source r e) = true := by
  cases r
  · exact decide_eq_true (Or.inl h : (e.1,e.2) ∈ E ∨ (e.2,e.1) ∈ E)
  · exact decide_eq_true (Or.inr h : (e.2,e.1) ∈ E ∨ (e.1,e.2) ∈ E)

theorem fan_bound {A : ArcStock b} (r : Bool) (u : Site b) (ok : Valid E)
    (simple : A.Nodup) (sub : A ⊆ rim O E) :
    mass (fan A r u) ≤ Round.neighbours E (sector r u) O [u] := by
  let key := fun e : Rim b => (source (!r) e).2
  have nd : ((fan A r u).map key).Nodup := by
    refine nodup_key (simple.filter _) ?_
    intro e he f hf eq
    have p := fan_mem.mp he
    have q := fan_mem.mp hf
    exact other_label (ok _ (rim_iff.mp (sub p.1)).1) (ok _ (rim_iff.mp (sub q.1)).1)
      (p.2.trans q.2.symm) eq
  apply Rat.natCast_le_natCast.mpr
  rw [List.countP_eq_length_filter,←List.length_map (f:=key)]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have p := fan_mem.mp he
  have q := rim_iff.mp (sub p.1)
  have k : (sector r u,key e) = source (!r) e :=
    Prod.ext (by rw [other_role (ok _ q.1),p.2]) rfl
  refine List.mem_filter.mpr ⟨other_outer q.2 _,?_⟩
  simp only [canSee,List.all_cons,List.all_nil,Bool.and_true]
  rw [k,←p.2]
  exact along q.1 r

end BHPT.PathCase.Engine.Clear
