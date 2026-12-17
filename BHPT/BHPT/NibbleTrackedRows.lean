module
public import BHPT.SurvivalPrediction

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def tracked (S : State G) (x : Fin v) : List (Fin m) := markedPositions S [x]
def rowStock (S : State G) (x : Fin v) (f : Fin m→Rat) : Rat := ((tracked S x).map f).sum

def rowTerms (S : State G) (x : Fin v) (f : Fin m→Rat) : List (SurvivalTerm v) :=
  (tracked S x).map fun e => ((G.support e).erase x,f e)

theorem tracked_mem {S : State G} {x : Fin v} {e : Fin m} :
    e∈tracked S x ↔ ((G.support e).all S.active=true ∧ x∈G.support e) := by
  simp [tracked,markedPositions,touching]

theorem all_erase (A : List (Fin v)) (f : Fin v→Bool) {x : Fin v} (hx : f x=true) :
    (A.erase x).all f=A.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h a ha
    by_cases e : a=x
    · subst a
      exact hx
    · exact h a ((List.mem_erase_of_ne e).mpr ha)
  · intro h a ha
    exact h a (List.mem_of_mem_erase ha)

theorem tracked_after (S : State G) (x : Fin v) (hold : Fin m→Bool) (drop : Fin v→Bool) :
    tracked (step S hold drop) x = (tracked S x).filter (fun e => (G.support e).all (remaining S hold drop)) := by
  unfold tracked markedPositions
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [touching,Bool.and_eq_true_iff,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,List.mem_singleton]
  constructor
  · rintro ⟨a,e1,e2,e3⟩
    refine ⟨a,?_,e1,e2,e3⟩
    intro u hu
    exact next_subset S hold drop (a u hu)
  · rintro ⟨a,_,e1,e2,e3⟩
    exact ⟨a,e1,e2,e3⟩

theorem surviving_row (S : State G) (x : Fin v) (f : Fin m→Rat) (ω : Address v m→Bool)
    (alive : liveAfter S x ω=true) :
    survivalScore S (rowTerms S x f) ω =
      rowStock (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) x f := by
  unfold survivalScore rowTerms rowStock
  rw [tracked_after,sum_filter_as_ite,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  change f e*indicator (((G.support e).erase x).all
    (remaining S (fun e => ω (.inl e)) (fun u => ω (.inr u)))) =
    (if (G.support e).all (remaining S (fun e => ω (.inl e)) (fun u => ω (.inr u))) then f e else 0)
  rw [all_erase _ _ alive]
  cases ((G.support e).all (remaining S (fun e => ω (.inl e)) (fun u => ω (.inr u)))) <;>
    simp [indicator]

theorem row_term_shape (S : State G) (x : Fin v) (f : Fin m→Rat) (B : Nat)
    (rank : ∀ e,(G.support e).length=B) :
    ∀ t∈rowTerms S x f, t.1.Nodup ∧ t.1.length=B-1 ∧ ∀ y∈t.1,S.active y=true := by
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  have h := tracked_mem.mp he
  refine ⟨(G.vertexNodup e).erase x,?_,?_⟩
  · change ((G.support e).erase x).length=B-1
    rw [List.length_erase_of_mem h.2,rank e]
  · intro y hy
    exact List.all_eq_true.mp h.1 y (List.mem_of_mem_erase hy)

end BHPT.Nibble
