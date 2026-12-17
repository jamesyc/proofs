module
public import BHPT.PathChestLinkRoute

@[expose] public section

/-! Two direct applications: balancing signed crossing residues
between whole classes, and filling a prescribed star of edge
corrections with signed triangles. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X Y : List (Fin b)}
  {c d : Role} {u e : Rat} {r s : Fin b → Rat}

theorem empty_arena (v : Valid E) (q : Rich E M X u) (sub : X ⊆ M) (c : Role) :
    Arena E M u X c [] :=
  ⟨v,q,sub,by simp [Admissible],List.nil_subset _⟩

theorem full_field (E : ArcStock b) (X : List (Fin b)) (c : Role) :
    fieldOf E X c [] = X := by simp [fieldOf,canSee]

theorem rectangle_route
    (v : Valid E) (q : Rich E M X u) (p : Rich E M Y u)
    (sx : X ⊆ M) (sy : Y ⊆ M)
    (dif : c ≠ d) (xp : 0 < mass X) (yp : 0 < mass Y) (u0 : 0 ≤ u)
    (h : Demand X Y r s e) :
    ∃ W, Solution X Y (contact E c d) r s (9*e*(u*u)) W := by
  have a := empty_arena v q sx c
  have z := empty_arena v p sy d
  have f := a.solve z dif (by simp) u0 xp yp (rows:=r) (cols:=s) (e:=e)
  rw [full_field,full_field] at f
  exact f h

theorem rooted_arena (v : Valid E) (q : Rich E M X u)
    (sub : X ⊆ M) (root : Site b) (ok : root.2 ∈ M) (dif : c ≠ root.1) :
    Arena E M u X c [root] :=
  ⟨v,q,sub,by simp [Admissible,dif],
    fun _ m => (List.mem_singleton.mp m).symm ▸ at_site.mpr ok⟩

def through (E : ArcStock b) (t : Site b) (c d : Role) (x y : Fin b) :=
  linked E (c,x) t && (linked E (d,y) t && contact E c d x y)

theorem triangle_route (v : Valid E) (q : Rich E M X u)
    (sub : X ⊆ M) (xp : 0 < mass X)
    (root : Site b) (ok : root.2 ∈ M) (ca : c ≠ root.1) (da : d ≠ root.1)
    (dif : c ≠ d) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (h : Demand X X r s e)
    (rx : ∀ x ∈ X, linked E (c,x) root ≠ true → r x = 0)
    (sy : ∀ y ∈ X, linked E (d,y) root ≠ true → s y = 0) :
    ∃ W, Solution X X (through E root c d) r s (9*(u*e)*(u*u)) W := by
  have a := rooted_arena v q sub root ok ca
  have z := rooted_arena v q sub root ok da
  obtain ⟨W,f⟩ := link_route a z dif (by simp) xp xp u0 e0 h
    (by simpa [canSee] using rx) (by simpa [canSee] using sy)
  have eq : agrees E [root] c d = through E root c d := by
    funext x y; simp [agrees,canSee,through]
  rw [eq] at f; exact ⟨W,f⟩

end BHPT.PathCase.Engine
