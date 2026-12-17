module
public import BHPT.PathChestPattern

@[expose] public section

/-! Reserving finite trades in a single host.  Their current
edge receipts are disjoint even though the hypothetical positive
rims need not be. -/
namespace BHPT.PathCase.Engine
variable {b i n m : Nat} {E A B : ArcStock b} {ban : List (Fin b)}

def labels (E : ArcStock b) := E.flatMap (fun e => [e.1.2,e.2.2])

theorem label_count (E : ArcStock b) : (labels E).length = E.length*2 :=
  ShortWords.flat_length E _ 2 (fun _ _ => rfl)

theorem has_labels {e : Dart (Site b)} (h : e ∈ E) :
    e.1.2 ∈ labels E ∧ e.2.2 ∈ labels E :=
  ⟨List.mem_flatMap.mpr ⟨e,h,by simp⟩,List.mem_flatMap.mpr ⟨e,h,by simp⟩⟩

structure Planted (E : ArcStock b) (ban : List (Fin b)) (n : Nat)
    (A : ArcStock b) : Prop where
  actual : A ⊆ E
  once : A.Nodup
  cost : A.length ≤ n
  fresh : ∀ e ∈ A, e.1.2 ∉ ban ∨ e.2.2 ∉ ban

namespace Planted

theorem empty (E : ArcStock b) (ban : List (Fin b)) (n : Nat) :
    Planted E ban n [] :=
  ⟨List.nil_subset _, List.nodup_nil, Nat.zero_le _, by simp⟩

theorem avoid (p : Planted E ban n A) {K : ArcStock b}
    (protectedSites : ∀ e ∈ K, e.1.2 ∈ ban ∧ e.2.2 ∈ ban) :
    ∀ x ∈ A, x ∉ K := by
  intro e he hk
  exact (p.fresh _ he).elim (fun h => h (protectedSites _ hk).1) (fun h => h (protectedSites _ hk).2)

theorem weak (p : Planted E ban n A) {bans : List (Fin b)}
    (sub : bans ⊆ ban) (size : n ≤ m) : Planted E bans m A :=
  ⟨p.actual,p.once,Nat.le_trans p.cost size,fun e h =>
    (p.fresh e h).imp (fun a k => a (sub k)) (fun a k => a (sub k))⟩

theorem append (p : Planted E ban n A) (q : Planted E (ban++labels A) m B) :
    Planted E ban (n+m) (A++B) := by
  have f := q.weak (bans := ban) (List.subset_append_left _ _) (Nat.le_refl m)
  refine ⟨List.append_subset.mpr ⟨p.actual,q.actual⟩,
    List.nodup_append.mpr ⟨p.once,q.once,?_⟩,?_,?_⟩
  · intro e he a ha eq
    subst a
    have no := q.avoid (K := A) (fun _ h =>
      ⟨List.mem_append.mpr (.inr (has_labels h).1),List.mem_append.mpr (.inr (has_labels h).2)⟩)
    exact no _ ha he
  · rw [List.length_append]
    exact Nat.add_le_add p.cost q.cost
  · intro e he
    exact (List.mem_append.mp he).elim (p.fresh _) (f.fresh _)

end Planted

namespace Pattern
variable {P : Pattern} {seed f : Nat → Site b}

theorem Partial.planted (p : P.Partial E seed ban P.stop f) :
    Planted E ban P.lines.length (P.lines.map (relabel f)) := by
  refine ⟨?_,nodup_key P.simple ?_,Nat.le_of_eq (List.length_map _),?_⟩
  · intro e he
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp he
    exact p.edges _ _ hm (P.ends hm).1 (P.ends hm).2.1
  · rintro ⟨x,y⟩ hm ⟨u,v⟩ hn eq
    have i := P.ends hm
    have j := P.ends hn
    exact Prod.ext (p.different _ i.1 _ j.1 (congrArg (fun e : Dart (Site b) => e.1.2) eq))
      (p.different _ i.2.1 _ j.2.1 (congrArg (fun e : Dart (Site b) => e.2.2) eq))
  · intro e he
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp he
    have w := P.ends hm
    exact w.2.2.1.imp (fun t => p.unused x t w.1) (fun t => p.unused y t w.2.1)

end Pattern

end BHPT.PathCase.Engine
