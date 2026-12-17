module
public import BHPT.PathChestFrame

@[expose] public section

/-! Integral triangle tilings and two-state trades.  A tiling
records every directed edge with its multiplicity. An activation
proof is not a merely signed linear combination of triangles. -/
namespace BHPT.PathCase.Engine

abbrev Dart (α : Type) := α × α
abbrev Stock (α : Type) := List (Dart α)

structure Face (α : Type) where
  a : α
  b : α
  c : α
  deriving DecidableEq

variable {α β : Type}
def Face.blocks (f : Face α) : Stock α := [(f.a,f.b),(f.b,f.c),(f.c,f.a)]
def Face.image (h : α → β) (f : Face α) : Face β := ⟨h f.a,h f.b,h f.c⟩
def relabel (h : α → β) (e : Dart α) : Dart β := (h e.1,h e.2)

def Tiled (E : Stock α) : Prop := ∃ F : List (Face α), (F.flatMap Face.blocks).Perm E
abbrev Balanced (E : Stock α) : Prop := (E.map Prod.fst).Perm (E.map Prod.snd)

theorem interchange (L K P Q : List α) :
    (L ++ K ++ (P ++ Q)).Perm (L ++ P ++ (K ++ Q)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc K P Q).append_left L

namespace Balanced
variable {A B : Stock α}
theorem perm (h : Balanced A) (e : A.Perm B) : Balanced B :=
  (e.symm.map Prod.fst).trans (h.trans (e.map Prod.snd))

theorem add (h : Balanced A) (p : Balanced B) : Balanced (A++B) := by
  unfold Balanced
  rw [List.map_append,List.map_append]
  exact h.append p

theorem remaining (h : Balanced (A++B)) (a : Balanced A) : Balanced B := by
  unfold Balanced at h
  rw [List.map_append,List.map_append] at h
  exact (List.perm_append_left_iff _).mp (h.trans (a.symm.append_right _))

end Balanced

namespace Tiled
variable {A B : Stock α}
theorem empty : Tiled ([] : Stock α) := ⟨[],.refl _⟩

theorem perm (h : Tiled A) (e : A.Perm B) : Tiled B := by
  obtain ⟨F,cover⟩ := h
  exact ⟨F, cover.trans e⟩

theorem add (h : Tiled A) (u : Tiled B) : Tiled (A++B) := by
  obtain ⟨F,cover⟩ := h
  obtain ⟨G,cover'⟩ := u
  exact ⟨F++G, by rw [List.flatMap_append]; exact cover.append cover'⟩

theorem balanced (h : Tiled A) : Balanced A := by
  obtain ⟨F,p⟩ := h
  apply Balanced.perm _ p
  clear p
  induction F with
  | nil => exact .refl _
  | cons a F ih =>
    rw [List.flatMap_cons]
    refine Balanced.add ?_ ih
    change [a.a,a.b,a.c].Perm [a.b,a.c,a.a]
    exact (List.perm_append_singleton a.a [a.b,a.c]).symm

theorem image (h : Tiled A) (f : α → β) : Tiled (A.map (relabel f)) := by
  obtain ⟨F,p⟩ := h
  refine ⟨F.map (Face.image f), List.Perm.trans ?_ (p.map (relabel f))⟩
  rw [List.flatMap_map,List.map_flatMap]
  rfl

theorem join {δ : Type} (D : List δ) (g : δ → Stock α)
    (ht : ∀ d ∈ D, Tiled (g d)) : Tiled (D.flatMap g) := by
  induction D with
  | nil => exact empty
  | cons x D ih =>
    rw [List.flatMap_cons]
    exact (ht x (by simp)).add (ih fun d h => ht d (List.mem_cons_of_mem _ h))

end Tiled

/-- The parked edges A can either be decomposed alone, or together
with exactly the specified old edges H. -/
structure Trade (A H : Stock α) : Prop where
  parked : Tiled A
  active : Tiled (A++H)

namespace Trade
variable {A H B K : Stock α}

theorem image (h : Trade A H) (f : α → β) :
    Trade (A.map (relabel f)) (H.map (relabel f)) :=
  ⟨h.parked.image f,by simpa only [List.map_append] using h.active.image f⟩

theorem add (h : Trade A H) (p : Trade B K) : Trade (A++B) (H++K) :=
  ⟨h.parked.add p.parked,(h.active.add p.active).perm (interchange A H B K)⟩

theorem bring (h : Trade A H) (p : Tiled B) : Trade (A++B) H := by
  have q : Trade B [] := ⟨p,by simpa using p⟩
  simpa using h.add q

theorem perm (h : Trade A H) (p : H.Perm K) : Trade A K :=
  ⟨h.parked,h.active.perm (p.append_left A)⟩

end Trade

/-- If a menu has individually switchable trades, *any*
subselection can be activated, including the empty one. Only
membership and distinctness of identifiers are needed; the candidate
rims need not themselves be mutually edge-disjoint. -/
theorem menu_trade {δ : Type} [DecidableEq δ] (D L : List δ)
    (stock rim : δ → Stock α) (dn : D.Nodup) (ln : L.Nodup) (sub : L ⊆ D)
    (h : ∀ d ∈ D, Trade (stock d) (rim d)) :
    Trade (D.flatMap stock) (L.flatMap rim) := by
  have park := Tiled.join D stock (fun x hx => (h x hx).parked)
  have selected : Trade (L.flatMap stock) (L.flatMap rim) := by
    have u : ∀ d ∈ L, Trade (stock d) (rim d) := fun d hd => h d (sub hd)
    clear ln sub
    induction L with
    | nil => exact ⟨Tiled.empty,Tiled.empty⟩
    | cons x L ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (u x (by simp)).add (ih fun y hy => u y (List.mem_cons_of_mem _ hy))
  let rest := Binary.complement D L
  have rem := Tiled.join rest stock (fun x hx => (h x (List.mem_filter.mp hx).1).parked)
  have total := (Binary.complement_partition dn ln sub).flatMap_right stock
  rw [List.flatMap_append] at total
  exact ⟨park,(selected.bring rem).active.perm (total.append_right _)⟩

end BHPT.PathCase.Engine
