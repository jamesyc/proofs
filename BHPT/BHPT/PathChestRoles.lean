module
public import BHPT.PathChestTiles

@[expose] public section

/-! The directed triangle graph on three copies of paired indices.
A role-labelled arc is a *single* object, allowing disjointness and
balance to be stated before any orientation is forgotten. -/

namespace BHPT.PathCase.Engine
open Orientation

inductive Role
  | x | y | z
  deriving DecidableEq, Repr

def Role.next : Role → Role
  | .x => .y
  | .y => .z
  | .z => .x

theorem Role.neq (c : Role) : c.next ≠ c := by cases c <;> decide
theorem Role.no_reverse (c : Role) : c.next.next ≠ c := by cases c <;> decide
theorem Role.thrice (c : Role) : c.next.next.next = c := by cases c <;> rfl

abbrev Site (b : Nat) := Role × Fin b
abbrev ArcStock (b : Nat) := Stock (Site b)

variable {b j : Nat} {C : Chest b j} {A : Direction b}

def ordered (e : Dart (Site b)) : Prop :=
  e.1.1.next = e.2.1 ∧ e.1.2 ≠ e.2.2

def Valid (E : ArcStock b) : Prop := ∀ e ∈ E, ordered e

def inRole (c : Role) (e : Arc b) : Dart (Site b) :=
  ((c,e.1),(c.next,e.2))

def full (C : Chest b j) (A : Direction b) : ArcStock b :=
  C.cross.map (inRole .x) ++ (A true).map (inRole .y) ++ (A false).map (inRole .z)

theorem valid_full (p : C.Frame A) : Valid (full C A) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with hm | hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact ⟨rfl,C.cross_ne _ ha⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl,(p.actual true).loop_free _ ha⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,(p.actual false).loop_free _ ha⟩

theorem role_nodup (c : Role) {L : List (Arc b)}
    (h : L.Nodup) : (L.map (inRole c)).Nodup :=
  nodup_key h (fun _ _ _ _ eq => Prod.ext
    (congrArg (fun e : Dart (Site b) => e.1.2) eq)
    (congrArg (fun e : Dart (Site b) => e.2.2) eq))

theorem role_of_mem {e : Dart (Site b)} {L : List (Arc b)} {c : Role}
    (h : e ∈ L.map (inRole c)) : e.1.1 = c := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem simple_full (p : C.Frame A) : (full C A).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨role_nodup _ C.cross_nodup,
    role_nodup _ (p.actual true).nd,?_⟩,role_nodup _ (p.actual false).nd,?_⟩
  · intro e he f hf eq
    subst f
    exact Role.neq .x ((role_of_mem hf).symm.trans (role_of_mem he))
  · intro e he f hf eq
    subst f
    rcases List.mem_append.mp he with h | h
    · exact Role.no_reverse .x ((role_of_mem hf).symm.trans (role_of_mem h))
    · exact Role.neq .y ((role_of_mem hf).symm.trans (role_of_mem h))

theorem tail_count (c d : Role) (L : List (Arc b)) (z : Fin b) :
    ((L.map (inRole c)).map Prod.fst).count (d,z) =
      if c = d then out L z else 0 := by
  rw [List.count_eq_countP,List.countP_map,List.countP_map,List.countP_eq_length_filter]
  by_cases ec : c = d
  · subst d
    rw [ite_eq_left rfl]
    unfold out Binary.load Binary.count
    apply congrArg List.length
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp [inRole]
  · rw [ite_eq_right ec]
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro a _ h
    exact ec (congrArg Prod.fst (beq_iff_eq.mp h))

theorem head_count (c d : Role) (L : List (Arc b)) (z : Fin b) :
    ((L.map (inRole c)).map Prod.snd).count (d,z) =
      if c.next = d then entering L z else 0 := by
  rw [List.count_eq_countP,List.countP_map,List.countP_map,List.countP_eq_length_filter]
  by_cases ec : c.next = d
  · subst d
    rw [ite_eq_left rfl]
    unfold entering Binary.load Binary.count
    apply congrArg List.length
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp [inRole]
  · rw [ite_eq_right ec]
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro a _ h
    exact ec (congrArg Prod.fst (beq_iff_eq.mp h))

theorem balanced_full (p : C.Frame A) : Balanced (full C A) := by
  apply List.perm_iff_count.mpr
  rintro ⟨c,x⟩
  obtain ⟨h,k,g⟩ := p.balance x
  simp only [full,List.map_append,List.count_append,tail_count,head_count]
  cases c <;> simp [Role.next,h,k,g]

end BHPT.PathCase.Engine
