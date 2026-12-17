module
public import BHPT.PathChestCascade

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! Conversion back to the physical chest retains the first list
as a literal prefix. This is essential: a fresh decomposition of the
same graph need not have any of the measured first-level counts. -/

def triple (t : Triangle b) : Trio b := (t.x,t.y,t.z)

theorem normalize_first (ok : Valid (bill D)) :
    ∃ L : List (Triangle b), L.map triple = D ∧ L.flatMap orderThree = bill D := by
  induction D with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons d D ih =>
    obtain ⟨x,y,z⟩ := d
    have h : bill ((x,y,z)::D) =
        ((.x,x),(.y,y))::((.y,y),(.z,z))::((.z,z),(.x,x))::bill D := rfl
    rw [h] at ok
    have xy : x ≠ y := (ok ((.x,x),(.y,y)) (by simp)).2
    have yz : y ≠ z := (ok ((.y,y),(.z,z)) (by simp)).2
    have zx : z ≠ x := (ok ((.z,z),(.x,x)) (by simp)).2
    obtain ⟨L,e,f⟩ := ih (fun u hu => ok u (by simp [hu]))
    refine ⟨⟨x,y,z,xy,zx,Ne.symm yz⟩::L,?_,?_⟩
    · rw [List.map_cons,e];rfl
    · rw [List.flatMap_cons,f];rfl

theorem Completion.first (ok : Valid E) (h : Completion E D) :
    ∃ L K : List (Triangle b), L.map triple = D ∧ ((L++K).flatMap orderThree).Perm E := by
  obtain ⟨R,g,p⟩ := h
  obtain ⟨L,e,u⟩ := normalize_first (D:=D)
    (fun _ hx => ok _ (p.subset (List.mem_append_left _ hx)))
  obtain ⟨K,f⟩ := indexed g (fun _ hx => ok _ (p.subset (List.mem_append_right _ hx)))
  refine ⟨L,K,e,?_⟩
  rw [List.flatMap_append,u]
  exact (f.append_left _).trans p

variable {j : Nat} {C : Chest b j} {B : Direction b} {s : Scale}

theorem Completion.cycles (frame : C.Frame B) (sol : Completion (full C B) D) :
    ∃ L K : List (Triangle b), L.map triple = D ∧ C.Cycles B (L++K) := by
  obtain ⟨L,K,e,q⟩ := sol.first (valid_full frame)
  have h (c : Role) := q.filterMap (pick c)
  have x := h .x
  have y := h .y
  have z := h .z
  simp only [role_entries, full, List.filterMap_append, same_role] at x y z
  refine ⟨L,K,e,?_,?_,?_⟩
  · simpa [directionAt] using x
  · simpa [directionAt] using y
  · simpa [directionAt] using z

theorem literal_cascade (frame : C.Frame B) (m : s.Calibrated p)
    (g : Vortex (full C B) s.a s.m s.T p (List.finRange b) I O V A R)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (I++O) q)
    (extra : menus.length ≤ (I++O).length^9) :
    ∃ L K : List (Triangle b), C.Cycles B (L++K) ∧
      Receipt s (s.view R I O p) (L.map triple) menus := by
  have loc : onCore (sites (List.finRange b)) (full C B) := by
    intro e _
    simp [at_site]
  obtain ⟨D,h,w⟩ := cascade m g loc menus safe extra
  obtain ⟨L,K,e,t⟩ := h.cycles frame
  exact ⟨L,K,t,e.symm ▸ w⟩

end BHPT.PathCase.Engine.Cascade
