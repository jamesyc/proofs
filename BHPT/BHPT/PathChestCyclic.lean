module
public import BHPT.PathChestFourth
public import BHPT.Orientation

@[expose] public section

/-! Physical orientation for Stage G.  An oriented edge on a
colour is a *name* for an actual unordered side edge.  The role
copies are X = minus heads, Y = plus tails, Z = pending labels.
Thus only arcs X→Y, Y→Z, Z→X appear, and every row needs exact
balance at each one of the three role copies. -/
namespace BHPT.PathCase
open Orientation

variable {b j : Nat}

theorem edge_name (x y : Fin b) (h : x ≠ y) :
    (Edge.ofDistinct x y h).val = name (x,y) := by
  by_cases e : x.val < y.val
  · simp [Edge.ofDistinct, e, name, Nat.le_of_lt e]
  · have ne : ¬ x.val ≤ y.val := fun t => h (Fin.ext (Nat.le_antisymm t (Nat.ge_of_not_lt e)))
    simp [Edge.ofDistinct, e, name, ne]

abbrev Orients (G : Graph b) (A : List (Arc b)) :=
  (A.map name).Perm (G.edges.map Subtype.val)

namespace Orients
variable {G : Graph b} {A : List (Arc b)} (h : Orients G A)

include h in
theorem length : A.length = G.edges.length := by
  simpa only [List.length_map] using h.length_eq

include h in
theorem simple : (A.map name).Nodup := by
  refine h.symm.nodup ?_
  exact nodup_key G.nodup fun _ _ _ _ => Subtype.ext

include h in
theorem nd : A.Nodup := nodup_of_key h.simple

include h in
theorem loop_free : ∀ a ∈ A, a.1 ≠ a.2 := by
  intro a ha
  have hm : name a ∈ G.edges.map Subtype.val := h.mem_iff.mp (List.mem_map_of_mem ha)
  obtain ⟨e,_,he⟩ := List.mem_map.mp hm
  apply name_preserves_loop_freedom.mp
  rw [← he]
  exact Edge.low_ne_high e

include h in
theorem degree (x : Fin b) : out A x + entering A x = G.degree x := by
  rw [both_load_eq_incident A x h.loop_free]
  have p := h.countP_eq (p := attached x)
  rw [List.countP_map, List.countP_map] at p
  have e : attached x ∘ name = attached x := by
    funext a
    unfold Function.comp name attached
    split <;> simp [or_comm]
  have f : (attached x ∘ Subtype.val : Edge b → Bool) =
      fun a => decide (x = a.low ∨ x = a.high) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    change decide (a.val.1 = x ∨ a.val.2 = x) = true ↔ decide (x = a.val.1 ∨ x = a.val.2) = true
    simp only [decide_eq_true_eq]
    grind
  rw [e,f,List.countP_eq_length_filter,List.countP_eq_length_filter] at p
  exact p

/- Removing a representation map is sound because side edges
are canonical unordered names, without parallel copies. -/
include h in
theorem strip {L : List (Edge b)}
    (p : (L.map Subtype.val).Perm (A.map name)) : L.Perm G.edges := by
  have e := p.trans h
  have nd : L.Nodup := nodup_of_key (p.symm.nodup h.simple)
  apply exact_cover nd G.nodup _ (by simpa only [List.length_map] using e.length_eq)
  intro a ha
  obtain ⟨u,hu,hk⟩ := List.mem_map.mp (e.mem_iff.mp (List.mem_map_of_mem ha))
  exact Subtype.ext hk ▸ hu

end Orients

def Triangle.yz (t : Triangle b) : Arc b := (t.y,t.z)
def Triangle.zx (t : Triangle b) : Arc b := (t.z,t.x)

abbrev Direction (b : Nat) := Bool → List (Arc b)

namespace Chest
variable (C : Chest b j)

def side (s : Bool) := if s then C.plus else C.minus
def demand (s : Bool) (z : Fin b) :=
  if s then C.incidence true z else (C.jobs z).length

theorem demand_mass (s : Bool) : Series (C.demand s) = (C.side s).edges.length := by
  have m := congrArg (fun f : Fin b → Nat => Series f) (funext C.minus_degree)
  have p := congrArg (fun f : Fin b → Nat => Series f) (funext C.plus_degree)
  change Series (fun z => C.minus.degree z) = Series _ at m
  change Series (fun z => C.plus.degree z) = Series _ at p
  rw [series_degree, series_add, series_count_fibres, series_count_fibres] at m p
  have eq := C.total
  cases s
  · change (Series fun z => (C.jobs z).length) = C.minus.edges.length
    simp only [jobs, ← List.countP_eq_length_filter, series_count_fibres]
    omega
  · change (Series fun z => C.cross.countP (fun e => e.2 == z)) = C.plus.edges.length
    rw [series_count_fibres]
    omega

theorem normal_minus (x : Fin b) : C.minus.degree x =
    out C.cross x + (C.jobs x).length := by
  rw [C.minus_degree]
  simp [out, Binary.load, Binary.count, jobs, List.countP_eq_length_filter,
    Bool.beq_eq_decide_eq]

theorem normal_plus (x : Fin b) : C.plus.degree x =
    entering C.cross x + (C.jobs x).length := by
  rw [C.plus_degree]
  simp [entering, Binary.load, Binary.count, jobs, List.countP_eq_length_filter,
    Bool.beq_eq_decide_eq]

structure Frame (A : Direction b) : Prop where
  actual : ∀ s, Orients (C.side s) (A s)
  exactOut : ∀ s x, out (A s) x = C.demand s x

structure Cycles (A : Direction b) (L : List (Triangle b)) : Prop where
  xy : (L.map Triangle.arc).Perm C.cross
  yz : (L.map Triangle.yz).Perm (A true)
  zx : (L.map Triangle.zx).Perm (A false)

variable {C} {A : Direction b}

theorem Frame.balance (F : C.Frame A) (x : Fin b) :
    entering (A false) x = out C.cross x ∧
    entering C.cross x = out (A true) x ∧
    entering (A true) x = out (A false) x := by
  have hm : out (A false) x + entering (A false) x = C.minus.degree x :=
    (F.actual false).degree x
  have hp : out (A true) x + entering (A true) x = C.plus.degree x :=
    (F.actual true).degree x
  have em : out (A false) x = (C.jobs x).length := F.exactOut false x
  have ep : out (A true) x = entering C.cross x := by
    rw [F.exactOut]
    simp [demand,incidence,entering,Binary.load,Binary.count,List.countP_eq_length_filter,
      Bool.beq_eq_decide_eq]
  rw [C.normal_minus] at hm
  rw [C.normal_plus] at hp
  omega

theorem Frame.physical {L : List (Triangle b)} (F : C.Frame A)
    (P : C.Cycles A L) : C.Physical L := by
  refine ⟨P.xy, (F.actual false).strip ?_, (F.actual true).strip ?_⟩
  · refine List.Perm.trans ?_ (P.zx.map name)
    rw [List.map_map, List.map_map]
    exact List.Perm.of_eq (List.map_congr_left fun t _ =>
      edge_name t.z t.x t.z_ne_x)
  · refine List.Perm.trans ?_ (P.yz.map name)
    rw [List.map_map, List.map_map]
    exact List.Perm.of_eq (List.map_congr_left fun t _ =>
      (edge_name t.z t.y t.z_ne_y).trans (name_swap (t.y,t.z)))

end Chest
end BHPT.PathCase
