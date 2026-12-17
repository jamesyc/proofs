module
public import BHPT.PathChestRunway
public import BHPT.AtomBulkFinishCutoff

@[expose] public section

/-! Cyclic triangles and their three side-labelled resources. -/
namespace BHPT.PathCase.Engine.Round
open Linear
variable {b : Nat}

abbrev Trio (b : Nat) := Fin b × Fin b × Fin b
abbrev EdgeRef (b : Nat) := Role × Fin b × Fin b

def corner (d : Trio b) : Role → Fin b
  | .x => d.1
  | .y => d.2.1
  | .z => d.2.2

def rotate (c : Role) (x y z : Fin b) : Trio b :=
  match c with
  | .x => (x,y,z)
  | .y => (z,x,y)
  | .z => (y,z,x)

def arm (d : Trio b) (c : Role) : EdgeRef b := (c,corner d c,corner d c.next)

def refs (d : Trio b) := colours.map (arm d)

theorem refs_simple (d : Trio b) : (refs d).Nodup :=
  nodup_key (show colours.Nodup by decide) (fun _ _ _ _ eq => congrArg Prod.fst eq)

theorem ref_mem {d : Trio b} {x : EdgeRef b} : x ∈ refs d ↔ arm d x.1 = x := by
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro e
    exact List.mem_map.mpr ⟨x.1,colours_all _,e⟩

theorem ref_rotate (c : Role) (x y z : Fin b) : (c,x,y) ∈ refs (rotate c x y z) := by
  rw [ref_mem]
  cases c <;> rfl

theorem rotate_ref {c : Role} {x y : Fin b} {d : Trio b} (h : (c,x,y) ∈ refs d) :
    rotate c x y (corner d c.prev) = d := by
  rcases d with ⟨a,b',g⟩
  rw [ref_mem] at h
  cases c <;> simp [arm,corner,Role.next] at h <;> simp [rotate,Role.prev,Role.next,corner,h]

theorem third_rotate (c : Role) (x y z : Fin b) :
    corner (rotate c x y z) c.prev = z := by cases c <;> rfl

theorem rotate_inj {c : Role} {x y z w : Fin b}
    (h : rotate c x y z = rotate c x y w) : z = w := by
  have e := congrArg (fun d => corner d c.prev) h
  rw [third_rotate,third_rotate] at e
  exact e

theorem two_arms {d f : Trio b} {c r : Role}
    (ne : c ≠ r) (q : arm d c = arm f c) (p : arm d r = arm f r) : d = f := by
  rcases d with ⟨x,y,z⟩
  rcases f with ⟨x',y',z'⟩
  cases c <;> cases r <;> simp [arm,corner,Role.next] at q p ne <;> grind

theorem determine {d f : Trio b} {u v : EdgeRef b} (ne : u ≠ v)
    (a : u ∈ refs d) (a' : u ∈ refs f) (b : v ∈ refs d) (b' : v ∈ refs f) : d = f := by
  rw [ref_mem] at a a' b b'
  exact two_arms (by intro eq; rw [eq,b] at a; exact ne a.symm)
    (a.trans a'.symm) (b.trans b'.symm)

def board (M : List (Fin b)) := grid colours (grid M M)
def cells (M : List (Fin b)) := grid M (grid M M)

theorem board_mem {e : EdgeRef b} {M : List (Fin b)} :
    e ∈ board M ↔ e.2.1 ∈ M ∧ e.2.2 ∈ M := by
  rw [board,grid_mem,grid_mem,and_iff_right (colours_all _)]

theorem cells_iff {M : List (Fin b)} {x y z : Fin b} (c : Role) :
    rotate c x y z ∈ cells M ↔ x ∈ M ∧ y ∈ M ∧ z ∈ M := by
  cases c <;> simp only [rotate,cells,grid_mem] <;> grind

theorem coordinate {d : Trio b} {M : List (Fin b)} (h : d ∈ cells M) (c : Role) :
    corner d c ∈ M := by
  rw [cells,grid_mem,grid_mem] at h
  cases c <;> simp only [corner] <;> grind

theorem refs_subset {d : Trio b} {M : List (Fin b)} (h : d ∈ cells M) :
    refs d ⊆ board M := by
  intro e he
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
  exact board_mem.mpr ⟨coordinate h c,coordinate h c.next⟩

end BHPT.PathCase.Engine.Round
