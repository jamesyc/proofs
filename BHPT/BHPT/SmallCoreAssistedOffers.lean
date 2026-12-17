module
public import BHPT.SmallCoreAssistedBusyBudgets

@[expose] public section

namespace BHPT.SmallCore.Assisted

def pairHeads (future : List (Fin w×Fin w)) : List (Fin w) :=
  future.flatMap (fun p => [p.1,p.2])

def pairTests (future : List (Fin w×Fin w)) : List (Test (Fin w)) :=
  future.map (fun p => .pair p.1 p.2)

theorem pair_test_heads (future : List (Fin w×Fin w)) :
    (pairTests future).flatMap Test.heads=pairHeads future := by
  induction future with
  | nil => rfl
  | cons p R ih =>
    change [p.1,p.2]++(pairTests R).flatMap Test.heads=[p.1,p.2]++pairHeads R
    rw [ih]

theorem pair_heads_len (future : List (Fin w×Fin w)) :
    (pairHeads future).length=2*future.length := by
  unfold pairHeads
  rw [List.length_flatMap]
  simpa [mass] using (mass_const future 2)

def onlySingles (Q occupied : List (Fin w)) (future : List (Fin w×Fin w)) : List (Fin w) :=
  maskForest Q (occupied++pairHeads future)

def testsAt (Q occupied : List (Fin w)) (future : List (Fin w×Fin w)) :
    List (Test (Fin w)) :=
  (onlySingles Q occupied future).map Test.single++pairTests future

theorem tests_heads_shape (Q occupied : List (Fin w)) (future : List (Fin w×Fin w)) :
    (testsAt Q occupied future).flatMap Test.heads=onlySingles Q occupied future++pairHeads future := by
  simp [testsAt,List.flatMap_append,only_head,pair_test_heads]

theorem tests_heads_sub {Q occupied : List (Fin w)} {future : List (Fin w×Fin w)}
    (pairInside : pairHeads future⊆Q) :
    (testsAt Q occupied future).flatMap Test.heads⊆Q := by
  rw [tests_heads_shape]
  intro x hx
  exact (List.mem_append.mp hx).elim (fun h => (mem_maskForest.mp h).1) (fun h => pairInside h)

theorem tests_heads_nodup {Q occupied : List (Fin w)} {future : List (Fin w×Fin w)}
    (Qnd : Q.Nodup) (paND : (pairHeads future).Nodup) :
    ((testsAt Q occupied future).flatMap Test.heads).Nodup := by
  rw [tests_heads_shape]
  exact List.nodup_append.mpr ⟨maskForest_nodup Qnd,paND,fun x hx y hy eq =>
    (mem_maskForest.mp hx).2 (List.mem_append_right _ (eq.symm ▸ hy))⟩

theorem tests_number {Q occupied : List (Fin w)} {future : List (Fin w×Fin w)}
    (Qnd : Q.Nodup) (pairND : (pairHeads future).Nodup) (pairInside : pairHeads future⊆Q) :
    (testsAt Q occupied future).length≤Q.length := by
  have h := (tests_heads_nodup (occupied:=occupied) Qnd pairND).length_le_of_subset
    (tests_heads_sub (occupied:=occupied) pairInside)
  rw [tests_heads_shape,List.length_append,pair_heads_len] at h
  have e : (testsAt Q occupied future).length=
      (onlySingles Q occupied future).length+future.length := by
    simp [testsAt,pairTests]
  omega

noncomputable def cleanOffers (B : Graph w) (E : List (Edge w)) (Q occupied bad : List (Fin w))
    (future : List (Fin w×Fin w)) (x : Fin w) : List (Fin w) := by
  classical
  exact (maskForest (onlySingles Q occupied future) bad).filter
    (fun y => decide ((debitForest B E).Adj x y))

theorem clean_offers_count (B : Graph w) (E : List (Edge w)) (Q occupied bad : List (Fin w))
    (future : List (Fin w×Fin w)) (x : Fin w) (Qnd : Q.Nodup)
    (base : ∀ y∈Q,x≠y→B.Adj x y) :
    Q.length≤(cleanOffers B E Q occupied bad future x).length+occupied.length+
      2*future.length+bad.length+(debitTargets E x).length+1 := by
  classical
  let banned := (occupied++pairHeads future)++(bad++[x]++debitTargets E x)
  have h := maskForest_length (R:=Q) (banned:=banned) Qnd
  have sub : maskForest Q banned⊆cleanOffers B E Q occupied bad future x := by
    intro y ym
    obtain ⟨q,good⟩ := mem_maskForest.mp ym
    have ds : y∉(occupied++pairHeads future) := fun hd => good (List.mem_append_left _ hd)
    have bs : y∉bad := fun hd => good (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hd)))
    have single : y∈onlySingles Q occupied future := mem_maskForest.mpr ⟨q,ds⟩
    have ne : x≠y := fun e => good (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr e.symm))))
    have real := base y q ne
    have edge := Graph.mem_edge_of_adj ne real
    have second := other_is_endpoint x (Edge.ofDistinct x y ne)
    have yes : (debitForest B E).Adj x y := by
      apply edge_from_both _ (mem_debitForest.mpr ⟨edge,?_⟩) (ofDistinct_incident ne)
        (by simpa only [other_ofDistinct ne] using second) ne
      intro old
      have t := incident_target (x:=x) (y:=y) (List.mem_map.mpr ⟨_,old,Leaf.name_ofDistinct ne⟩)
      exact good (List.mem_append_right _ (List.mem_append_right _ t))
    exact List.mem_filter.mpr ⟨mem_maskForest.mpr ⟨single,bs⟩,decide_eq_true yes⟩
  have b := (maskForest_nodup (banned:=banned) Qnd).length_le_of_subset sub
  have k : banned.length=occupied.length+2*future.length+bad.length+(debitTargets E x).length+1 := by
    simp [banned,pair_heads_len]
    omega
  rw [k] at h
  omega

/-- A single numerical budget for the mandatory centers and optional
outside site, without competing with future guard pairs. -/
theorem enough_mandatory (q occ future bad deg mandatory badWant available : Nat)
    (big : 1000000≤q) (occSmall : 1000*occ≤q)
    (fSmall : 9*future≤q) (badSmall : 10000*bad≤q)
    (edgeSmall : 100*deg≤45*q)
    (mSmall : 1000*mandatory≤q) (wish : badWant≤2*bad)
    (enough : q≤available+occ+2*future+bad+deg+1) :
    mandatory+badWant≤available := by omega

end BHPT.SmallCore.Assisted
