module
public import BHPT.SmallCoreAssistedClosedTrace

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Use the same predicate used in the probability argument. Masking
the now-occupied single labels takes a sublist, not another sample. -/
def badProbes (Q occupied : List (Fin w)) (future : List (Fin w×Fin w))
    (bad : Test (Fin w) → Bool) : List (Test (Fin w)) :=
  (testsAt Q occupied future).filter bad

def goodSingles (Q occupied : List (Fin w)) (future : List (Fin w×Fin w))
    (bad : Test (Fin w) → Bool) : List (Fin w) :=
  (onlySingles Q occupied future).filter (fun u => !bad (.single u))

def goodPairs (future : List (Fin w×Fin w)) (bad : Test (Fin w) → Bool) :
    List (Test (Fin w)) := (pairTests future).filter (fun t => !bad t)

theorem active_tests_sublist (Q occupied : List (Fin w)) (future : List (Fin w×Fin w)) :
    List.Sublist (testsAt Q occupied future) (testsAt Q [] future) := by
  have p : onlySingles Q occupied future=(onlySingles Q [] future).filter
      (fun x => !decide (x∈occupied)) := by
    simp only [onlySingles,List.nil_append,maskForest,List.filter_filter]
    apply List.filter_congr
    intro u _
    by_cases a : u∈occupied <;> by_cases b : u∈pairHeads future <;> simp [a,b]
  rw [testsAt,testsAt,p]
  exact (List.filter_sublist.map _).append_right _

theorem bad_probe_count (Q occupied : List (Fin w)) (future : List (Fin w×Fin w))
    (bad : Test (Fin w)→Bool) :
    (badProbes Q occupied future bad).length≤(badProbes Q [] future bad).length :=
  ((active_tests_sublist Q occupied future).filter _).length_le

theorem test_partition (Q occupied : List (Fin w)) (future : List (Fin w×Fin w))
    (bad : Test (Fin w)→Bool) :
    ((badProbes Q occupied future bad).flatMap Test.heads++goodSingles Q occupied future bad++
      (goodPairs future bad).flatMap Test.heads).Perm ((testsAt Q occupied future).flatMap Test.heads) := by
  have eq : (goodSingles Q occupied future bad).map Test.single =
      ((onlySingles Q occupied future).map Test.single).filter (fun t => !bad t) := by
    rw [List.filter_map]
    rfl
  have h1 : ((badProbes Q occupied future bad)++
      ((goodSingles Q occupied future bad).map Test.single++goodPairs future bad)).Perm
      (testsAt Q occupied future) := by
    rw [eq]
    change ((testsAt Q occupied future).filter bad++
      (((onlySingles Q occupied future).map Test.single).filter (fun t => !bad t)++
      (pairTests future).filter (fun t => !bad t))).Perm _
    rw [←List.filter_append]
    exact List.filter_append_perm bad (testsAt Q occupied future)
  have h := (h1.map Test.heads).flatten
  simpa only [List.map_append,List.flatten_append,←List.flatMap_def,only_head,List.append_assoc] using h

theorem closed_test_heads {Q occupied : List (Fin w)} {future : List (Fin w×Fin w)}
    (Qnd : Q.Nodup) (pairND : (pairHeads future).Nodup) (inside : pairHeads future⊆Q)
    (free : ∀ x∈pairHeads future,x∉occupied)
    (bad : Test (Fin w)→Bool) :
    let H := (badProbes Q occupied future bad).flatMap Test.heads++
           goodSingles Q occupied future bad++(goodPairs future bad).flatMap Test.heads
    H.Nodup ∧ H.length≤Q.length ∧ H⊆Q ∧
      (∀ x∈H,x∉occupied) ∧ ∀ x∈Q,x∈occupied∨x∈H := by
  let H := (badProbes Q occupied future bad).flatMap Test.heads++
           goodSingles Q occupied future bad++(goodPairs future bad).flatMap Test.heads
  have eq : H.Perm ((testsAt Q occupied future).flatMap Test.heads) := test_partition _ _ _ _
  have dn := eq.nodup_iff.mpr (tests_heads_nodup Qnd pairND)
  have sub : H⊆Q := fun x hx => tests_heads_sub inside (eq.mem_iff.mp hx)
  refine ⟨dn,dn.length_le_of_subset sub,sub,?_,?_⟩
  · intro x hx
    have hm := eq.mem_iff.mp hx
    rw [tests_heads_shape] at hm
    exact (List.mem_append.mp hm).elim
      (fun h e => (mem_maskForest.mp h).2 (List.mem_append_left _ e)) (free x)
  · intro x hx
    by_cases taken : x∈occupied
    · exact .inl taken
    · apply Or.inr
      apply eq.mem_iff.mpr
      rw [tests_heads_shape]
      by_cases g : x∈pairHeads future
      · exact List.mem_append_right _ g
      · exact List.mem_append_left _ (mem_maskForest.mpr ⟨hx,fun a =>
          (List.mem_append.mp a).elim taken g⟩)

theorem good_single_rich {Q occupied : List (Fin w)} {future : List (Fin w×Fin w)}
    (score : Test (Fin w)→Nat) {q : Nat} {t : Test (Fin w)}
    (ok : t∈(goodSingles Q occupied future (fun t => decide (score t<3*q))).map Test.single++
      goodPairs future (fun t => decide (score t<3*q))) : 3*q≤score t := by
  apply Nat.le_of_not_gt
  rcases List.mem_append.mp ok with single|pair
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp single
    have e := (List.mem_filter.mp hu).2
    simpa using e
  · have e := (List.mem_filter.mp pair).2
    simpa using e

end BHPT.SmallCore.Assisted
