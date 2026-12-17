module
public import BHPT.PathChestModel
public import BHPT.SmallCoreHall

@[expose] public section

/-! Physical triangles and the two independent open sites of a path.
All maps forget specific roles. In particular a guest is not supplied
by a physical triangle decomposition. -/

namespace BHPT.PathCase

variable {b j : Nat}

section Lists
variable {α β : Type}

theorem key_injective {L : List α} {k : α → β} (nd : (L.map k).Nodup)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (eq : k a = k b) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c l ih =>
    rcases List.nodup_cons.mp nd with ⟨hc,hn⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hc (List.mem_map.mpr ⟨b,hb',eq.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hc (List.mem_map.mpr ⟨a,ha',eq⟩))
      · exact ih hn ha' hb'

theorem nodup_of_key {L : List α} {k : α → β} (nd : (L.map k).Nodup) :
    L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rcases List.nodup_cons.mp nd with ⟨h,ht⟩
    exact List.nodup_cons.mpr ⟨fun hx => h (List.mem_map.mpr ⟨x,hx,rfl⟩),ih ht⟩

theorem nodup_key {L : List α} (nd : L.Nodup) {k : α → β}
    (inj : ∀ a ∈ L, ∀ b ∈ L, k a = k b → a = b) : (L.map k).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons c l ih =>
    rcases List.nodup_cons.mp nd with ⟨hc,hn⟩
    refine List.nodup_cons.mpr ⟨?_,ih hn ?_⟩
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      have hxc := inj x (List.mem_cons_of_mem _ hx) c (by simp) he
      exact hc (hxc ▸ hx)
    · exact fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem nodup_attachment {L : List α} (nd : L.Nodup) : L.attach.Nodup := by
  apply nodup_of_key (k := Subtype.val)
  simpa using nd

theorem exact_cover [DecidableEq α] {L K : List α}
    (nl : L.Nodup) (nk : K.Nodup) (sub : L ⊆ K) (len : L.length = K.length) :
    L.Perm K := by
  have hlen := SmallCore.Hall.length_without nk nl sub
  have hx : (SmallCore.Hall.without K L).length = 0 := by omega
  simpa only [List.eq_nil_of_length_eq_zero hx, List.append_nil] using
    SmallCore.Hall.perm_without nk nl sub
end Lists

/-- The three roles are separate copies of the index set. Equal
physical labels even in different roles are prohibited. -/
structure Triangle (b : Nat) where
  x : Fin b
  y : Fin b
  z : Fin b
  x_ne_y : x ≠ y
  z_ne_x : z ≠ x
  z_ne_y : z ≠ y
  deriving DecidableEq

namespace Triangle

def arc (t : Triangle b) := (t.x,t.y)
def minusEdge (t : Triangle b) := Edge.ofDistinct t.z t.x t.z_ne_x
def plusEdge (t : Triangle b) := Edge.ofDistinct t.z t.y t.z_ne_y
def atRow (t : Triangle b) (s : Fin j) : Diamond b j :=
  ⟨t.x,t.y,t.z,s,t.x_ne_y,t.z_ne_x,t.z_ne_y⟩

end Triangle

def Diamond.physical (d : Diamond b j) : Triangle b :=
  ⟨d.x,d.y,d.z,d.x_ne_y,d.z_ne_x,d.z_ne_y⟩

@[simp] theorem Triangle.atRow_physical (t : Triangle b) (s : Fin j) :
    (t.atRow s).physical = t := rfl

structure Chest.Physical (C : Chest b j) (L : List (Triangle b)) : Prop where
  cross : (L.map Triangle.arc).Perm C.cross
  minus : (L.map Triangle.minusEdge).Perm C.minus.edges
  plus : (L.map Triangle.plusEdge).Perm C.plus.edges

def fibre (L : List (Triangle b)) (z : Fin b) := L.filter fun t => t.z == z

def Chest.jobs (C : Chest b j) (z : Fin b) := C.pending.filter fun a => a.2 == z

@[simp] theorem mem_fibre {L : List (Triangle b)} {z : Fin b} {t : Triangle b} :
    t ∈ fibre L z ↔ t ∈ L ∧ t.z = z := by simp [fibre]

@[simp] theorem Chest.mem_jobs {C : Chest b j} {z : Fin b} {a : Fin j × Fin b} :
    a ∈ C.jobs z ↔ a ∈ C.pending ∧ a.2 = z := by simp [Chest.jobs]

private theorem incident_ofDistinct (z x y : Fin b) (ne : x ≠ y) :
    (if decide (z = (Edge.ofDistinct x y ne).low ∨ z = (Edge.ofDistinct x y ne).high)
       then 1 else 0) =
    (if x == z then 1 else 0) + (if y == z then 1 else 0) := by
  unfold Edge.low Edge.high Edge.ofDistinct
  split <;> by_cases hx : x = z <;> by_cases hy : y = z
  all_goals first
    | exact False.elim (ne (hx.trans hy.symm))
    | simp only [beq_iff_eq, decide_eq_true_eq] <;> grind

theorem count_incident (L : List (Triangle b)) (z : Fin b) :
    (L.map Triangle.minusEdge).countP (fun e => decide (z = e.low ∨ z = e.high)) =
    L.countP (fun t => t.z == z) + L.countP (fun t => t.x == z) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.countP_cons, ih, List.countP_cons, List.countP_cons]
    unfold Triangle.minusEdge
    rw [incident_ofDistinct]
    omega

namespace Chest.Physical
variable {C : Chest b j} {L : List (Triangle b)}

theorem nodup (h : C.Physical L) : L.Nodup :=
  nodup_of_key (h.cross.symm.nodup C.cross_nodup)

theorem size (h : C.Physical L) : L.length = C.pending.length := by
  simpa using h.cross.length_eq.trans C.total

/-- The correct number of rows in each actual guest-assignment fibre
is forced by the two edge stocks, not an extra decomposition premise. -/
theorem fibre_size (h : C.Physical L) (z : Fin b) :
    (fibre L z).length = (C.jobs z).length := by
  have hd := C.minus_degree z
  unfold Graph.degree at hd
  rw [← List.countP_eq_length_filter, ← h.minus.countP_eq,
      count_incident, ← h.cross.countP_eq, List.countP_map] at hd
  unfold fibre Chest.jobs
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  change L.countP (fun t => t.z == z) + L.countP (fun t => t.x == z) =
    L.countP (fun t => t.x == z) + C.pending.countP (fun a => a.2 == z) at hd
  omega

theorem fibre_left (h : C.Physical L) (z : Fin b) :
    ((fibre L z).map Triangle.x).Nodup := by
  apply nodup_key (h.nodup.filter _)
  intro a ha b hb he
  have ha' := mem_fibre.mp ha
  have hb' := mem_fibre.mp hb
  apply key_injective (h.minus.symm.nodup C.minus.nodup) ha'.1 hb'.1
  have hz : a.z = b.z := ha'.2.trans hb'.2.symm
  unfold Triangle.minusEdge
  simp only [hz,he]

theorem fibre_right (h : C.Physical L) (z : Fin b) :
    ((fibre L z).map Triangle.y).Nodup := by
  apply nodup_key (h.nodup.filter _)
  intro a ha b hb he
  have ha' := mem_fibre.mp ha
  have hb' := mem_fibre.mp hb
  apply key_injective (h.plus.symm.nodup C.plus.nodup) ha'.1 hb'.1
  have hz : a.z = b.z := ha'.2.trans hb'.2.symm
  unfold Triangle.plusEdge
  simp only [hz,he]

end Chest.Physical

/-- Separate physical coverage from assignment. -/
structure Chest.Paints (C : Chest b j) (L : List (Triangle b)) (D : List (Diamond b j)) :
    Prop where
  projects : (D.map Diamond.physical).Perm L
  pending : (D.map Diamond.req).Perm C.pending
  minusFresh : ∀ d ∈ D, C.freeMinus d.s d.x = true
  plusFresh : ∀ d ∈ D, C.freePlus d.s d.y = true
  minusOnce : (D.map Diamond.minusSlot).Nodup
  plusOnce : (D.map Diamond.plusSlot).Nodup

theorem Chest.Paints.uses {C : Chest b j} {L : List (Triangle b)}
    {D : List (Diamond b j)} (h : C.Paints L D) (p : C.Physical L) : C.Uses D := by
  refine ⟨?_,?_,?_,h.pending,h.minusFresh,h.plusFresh,h.minusOnce,h.plusOnce⟩
  · have e := (h.projects.map Triangle.arc).trans p.cross
    rw [List.map_map] at e
    exact e
  · have e := (h.projects.map Triangle.minusEdge).trans p.minus
    rw [List.map_map] at e
    exact e
  · have e := (h.projects.map Triangle.plusEdge).trans p.plus
    rw [List.map_map] at e
    exact e

end BHPT.PathCase
