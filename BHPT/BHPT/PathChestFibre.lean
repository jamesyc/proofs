module
public import BHPT.PathChestTriangles

@[expose] public section

/-! Assign a single full fibre by a finite relation.  Previously used
minus/plus sites are deleted separately.  The module proves the
matching-to-diamond step without a design or rounding axiom. -/
namespace BHPT.PathCase

open SmallCore.Hall

variable {b j : Nat} {C : Chest b j} {L : List (Triangle b)}
    {D E : List (Diamond b j)} {z : Fin b}

def Chest.openSlot (C : Chest b j) (D : List (Diamond b j))
    (t : Triangle b) (a : Fin j × Fin b) : Prop :=
  t.z = a.2 ∧ C.freeMinus a.1 t.x = true ∧ C.freePlus a.1 t.y = true ∧
  (a.1,t.x) ∉ D.map Diamond.minusSlot ∧ (a.1,t.y) ∉ D.map Diamond.plusSlot

instance (C : Chest b j) (D : List (Diamond b j)) :
    DecidableRel (C.openSlot D) := fun _ _ => by unfold Chest.openSlot; infer_instance

/-- A prefix need not contain all paths, but all its occupied slots
are distinct in their respective stocks. -/
structure Chest.Valid (C : Chest b j) (D : List (Diamond b j)) : Prop where
  minusFresh : ∀ d ∈ D, C.freeMinus d.s d.x = true
  plusFresh : ∀ d ∈ D, C.freePlus d.s d.y = true
  minusOnce : (D.map Diamond.minusSlot).Nodup
  plusOnce : (D.map Diamond.plusSlot).Nodup

theorem Chest.valid_nil (C : Chest b j) : C.Valid [] := by
  constructor <;> simp

/-- A literal full matching of a previously unused fibre, in the
actual remaining bipartite graph. -/
structure Chest.Step (C : Chest b j) (L : List (Triangle b))
    (z : Fin b) (D E : List (Diamond b j)) : Prop where
  physical : (E.map Diamond.physical).Perm (fibre L z)
  requests : (E.map Diamond.req).Perm (C.jobs z)
  fresh : ∀ d ∈ E, C.openSlot D d.physical d.req

theorem Chest.Step.valid (p : C.Physical L) (s : C.Step L z D E)
    (old : C.Valid D) : C.Valid (D ++ E) := by
  have xnd : (E.map Diamond.x).Nodup := by
    have x := (s.physical.map Triangle.x).symm.nodup (p.fibre_left z)
    rw [List.map_map] at x
    exact x
  have ynd : (E.map Diamond.y).Nodup := by
    have y := (s.physical.map Triangle.y).symm.nodup (p.fibre_right z)
    rw [List.map_map] at y
    exact y
  have mn : (E.map Diamond.minusSlot).Nodup :=
    nodup_key (nodup_of_key xnd) fun _ ha _ hb e => key_injective xnd ha hb (congrArg Prod.snd e)
  have pn : (E.map Diamond.plusSlot).Nodup :=
    nodup_key (nodup_of_key ynd) fun _ ha _ hb e => key_injective ynd ha hb (congrArg Prod.snd e)
  constructor
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact old.minusFresh d h
    · exact (s.fresh d h).2.1
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact old.plusFresh d h
    · exact (s.fresh d h).2.2.1
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨old.minusOnce,mn,?_⟩
    rintro a ha _ hb rfl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    exact (s.fresh d hd).2.2.2.1 ha
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨old.plusOnce,pn,?_⟩
    rintro a ha _ hb rfl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    exact (s.fresh d hd).2.2.2.2 ha

namespace Chest

variable (C L z D)

abbrev Picker := Selection (C.openSlot D) (fibre L z) (C.jobs z)

def colour (M : Picker C L D z) : List (Diamond b j) :=
  (fibre L z).attach.map fun u => u.val.atRow (M.pick u).1

variable {C L z D}

theorem colour_step (p : C.Physical L) (M : Picker C L D z) :
    C.Step L z D (colour C L D z M) := by
  have q (u : {t // t ∈ fibre L z}) :
      (u.val.atRow (M.pick u).1).req = M.pick u :=
    Prod.ext rfl (M.legal u).2.1
  constructor
  · unfold colour
    rw [List.map_map]
    change ((fibre L z).attach.map Subtype.val).Perm _
    simp
  · unfold colour
    rw [List.map_map]
    have eq : (Diamond.req ∘ fun u : {t // t ∈ fibre L z} =>
        u.val.atRow (M.pick u).1) = M.pick := funext q
    rw [eq]
    apply exact_cover
    · exact nodup_key (nodup_attachment (p.nodup.filter _)) fun _ _ _ _ e => M.injective e
    · exact C.pending_nodup.filter _
    · intro a ha
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      exact (M.legal u).1
    · simpa using p.fibre_size z
  · intro d hd
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    rw [q]
    exact (M.legal u).2

theorem step_of_cuts (p : C.Physical L)
    (hall : CutCondition (C.openSlot D) (fibre L z) (C.jobs z)) :
    ∃ E, C.Step L z D E := by
  obtain ⟨M⟩ := solve _ (p.nodup.filter _) (C.pending_nodup.filter _) hall
  exact ⟨_,colour_step p M⟩

end Chest

/-- Stated with the actual suffix: if a step can be chosen while
maintaining an invariant, the result pays every request and edge. -/
def Chest.Progress (C : Chest b j) (L : List (Triangle b))
    (todo : List (Fin b)) (D : List (Diamond b j)) : Prop :=
  C.Valid D ∧
  ((D.map Diamond.physical) ++ todo.flatMap (fibre L)).Perm L ∧
  ((D.map Diamond.req) ++ todo.flatMap C.jobs).Perm C.pending

theorem Chest.Progress.advance {rest : List (Fin b)}
    (old : C.Progress L (z::rest) D)
    (p : C.Physical L) (s : C.Step L z D E) : C.Progress L rest (D++E) := by
  refine ⟨s.valid p old.1,?_,?_⟩
  · rw [List.map_append,List.append_assoc]
    exact ((s.physical.append_right _).append_left _).trans old.2.1
  · rw [List.map_append,List.append_assoc]
    exact ((s.requests.append_right _).append_left _).trans old.2.2

theorem Chest.Progress.finish (done : C.Progress L [] D) (p : C.Physical L) :
    C.Solved := by
  have h : C.Paints L D :=
    ⟨by simpa using done.2.1, by simpa using done.2.2, done.1.minusFresh, done.1.plusFresh,
      done.1.minusOnce,done.1.plusOnce⟩
  exact ⟨D,h.uses p⟩


theorem count_bins {α : Type} [DecidableEq α] (M : List α) (key : α → Fin b)
    (a : α) {zs : List (Fin b)} (nz : zs.Nodup) :
    (zs.flatMap fun z => M.filter (fun t => key t == z)).count a =
       if key a ∈ zs then M.count a else 0 := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hd := List.nodup_cons.mp nz
    rw [List.flatMap_cons,List.count_append,ih hd.2]
    by_cases eq : key a = z
    · rw [List.count_filter (by simp [eq])]
      simp [eq, hd.1]
    · have abs : a ∉ M.filter (fun t => key t == z) := by simp [eq]
      simp [List.count_eq_zero_of_not_mem abs,eq]

theorem partition_bins {α : Type} [DecidableEq α] (M : List α) (key : α → Fin b) :
    ((List.finRange b).flatMap fun z => M.filter (fun t => key t == z)).Perm M := by
  apply List.perm_iff_count.mpr
  intro a
  rw [count_bins M key a (List.nodup_finRange b),ite_eq_left (List.mem_finRange _)]

theorem Chest.Progress.init (C : Chest b j) (L : List (Triangle b)) :
    C.Progress L (List.finRange b) [] := by
  exact ⟨C.valid_nil,partition_bins L Triangle.z,partition_bins C.pending Prod.snd⟩

/-- The invariant may depend on the remaining ordered suffix
and on all earlier choices. Its extension is a genuine obligation. -/
theorem Chest.solve_of_progress (p : C.Physical L)
    (Good : List (Fin b) → List (Diamond b j) → Prop)
    (start : Good (List.finRange b) [])
    (next : ∀ z zs D, C.Progress L (z::zs) D → (z::zs).Nodup → Good (z::zs) D →
      ∃ E, C.Step L z D E ∧ Good zs (D++E)) : C.Solved := by
  have go (zs : List (Fin b)) (D : List (Diamond b j))
      (pr : C.Progress L zs D) (nd : zs.Nodup) (ok : Good zs D) : C.Solved := by
    induction zs generalizing D with
    | nil => exact pr.finish p
    | cons z zs ih =>
      obtain ⟨E,step,keep⟩ := next z zs D pr nd ok
      exact ih _ (pr.advance p step) (List.nodup_cons.mp nd).2 keep
  exact go _ _ (.init C L) (List.nodup_finRange b) start

end BHPT.PathCase
