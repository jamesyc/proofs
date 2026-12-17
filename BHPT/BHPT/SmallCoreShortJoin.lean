module
public import BHPT.SmallCoreAppendRefinement
public import BHPT.SmallCoreRegularMerge

@[expose] public section

namespace BHPT.SmallCore

private theorem short_count (F : Family g) (n : Nat)
    (h : ∀ i j, (F i).size≤n/2 → (F j).size≤n/2 → i=j) :
    (FamilySplit.labels (fun i => decide ((F i).size≤n/2))).length≤1 := by
  let L := FamilySplit.labels (fun i => decide ((F i).size≤n/2))
  by_cases z : L=[]
  · simp [show (FamilySplit.labels (fun i => decide ((F i).size≤n/2)))=L from rfl,z]
  · have pos : 0<L.length := List.length_pos_iff.mpr z
    let j : Fin L.length := ⟨0,pos⟩
    have nd : L.Nodup := (List.nodup_finRange g).filter _
    have sub : L ⊆ [L.get j] := by
      intro i hi
      have one : (F i).size≤n/2 := of_decide_eq_true (List.mem_filter.mp hi).2
      have two : (F (L.get j)).size≤n/2 := of_decide_eq_true (FamilySplit.always _ j)
      simp only [List.mem_singleton]
      exact h i _ one two
    simpa [L] using nd.length_le_of_subset sub

private theorem two_short_count (F : Family a) (G : Family b) (n : Nat)
    (fa : ∀ i j, (F i).size≤n/2 → (F j).size≤n/2 → i=j)
    (ga : ∀ i j, (G i).size≤n/2 → (G j).size≤n/2 → i=j) :
    (FamilySplit.labels (fun i => decide (((Family.append F G) i).size≤n/2))).length≤2 := by
  let p := fun i => decide (((Family.append F G) i).size≤n/2)
  have hf := short_count F n fa
  have hg := short_count G n ga
  have e : Series (fun i => if p i then 1 else 0) =
      Series (fun i : Fin a => if decide ((F i).size≤n/2) then 1 else 0) +
      Series (fun i : Fin b => if decide ((G i).size≤n/2) then 1 else 0) := by
    unfold Series
    rw [List.ofFn_add,List.sum_append]
    congr 2
    · apply congrArg List.ofFn
      funext i
      change (if p (i.castAdd b)=true then 1 else 0) = _
      rw [show p (i.castAdd b)=decide ((F i).size≤n/2) by unfold p; rw [append_left_cell]]
    · apply congrArg List.ofFn
      funext i
      rw [show p (i.natAdd a)=decide ((G i).size≤n/2) by unfold p; rw [append_right_cell]]
  have count {k : Nat} (q : Fin k→Bool) :
      (FamilySplit.labels q).length = Series (fun i => if q i then 1 else 0) := by
    rw [← Nat.one_mul (FamilySplit.labels q).length, ← DegreeLedger.sum_map_const,
      FamilySplit.labels, DegreeLedger.sum_filter_as_weight]
    simp only [Series,List.finRange,List.map_ofFn]
    rfl
  rw [count] at hf hg
  change (FamilySplit.labels p).length≤2
  rw [count,e]
  omega

structure ShortJoin (F : Family a) (G : Family b) (n T : Nat) where
  count : Nat
  family : Family count
  restore : Refinement (Family.append F G) family
  bounded : ∀ i,(family i).size≤n
  core : ∀ i,(family i).coreExcess≤T
  short : ∀ i j,(family i).size≤n/2 → (family j).size≤n/2 → i=j
  exactMass : totalEdges family=totalEdges F+totalEdges G

/-- Join two bounded-core lists with one short guest each. Only those
short guests are wedged; all long guests retain their actual identity. -/
theorem join_short (F : Family a) (G : Family b) (n T₀ T : Nat)
    (fFit : ∀ i,(F i).size≤n) (gFit : ∀ i,(G i).size≤n)
    (fCore : ∀ i,(F i).coreExcess≤T₀) (gCore : ∀ i,(G i).coreExcess≤T₀)
    (fShort : ∀ i j,(F i).size≤n/2 → (F j).size≤n/2 → i=j)
    (gShort : ∀ i j,(G i).size≤n/2 → (G j).size≤n/2 → i=j)
    (room : 2*T₀≤T) : Nonempty (ShortJoin F G n T) := by
  let H := Family.append F G
  let p := fun i => decide ((H i).size≤n/2)
  let S := FamilySplit.yes H p
  let L := FamilySplit.no H p
  have allFit (i : Fin (a+b)) : (H i).size≤n := by
    induction i using Fin.addCases with
    | left i => simpa only [H,append_left_cell] using fFit i
    | right i => simpa only [H,append_right_cell] using gFit i
  have allCore (i : Fin (a+b)) : (H i).coreExcess≤T₀ := by
    induction i using Fin.addCases with
    | left i => simpa only [H,append_left_cell] using fCore i
    | right i => simpa only [H,append_right_cell] using gCore i
  have supply := two_short_count F G n fShort gShort
  obtain ⟨M⟩ := Regular.merge S (fun _ => (0 : Fin 1))
  have bin_all (f : Tree→Nat) :
      binLoad (fun i => f (S i)) (fun _ => (0 : Fin 1)) 0 = Series (fun i => f (S i)) := by
    unfold binLoad
    simp only [ite_true]
  have sum_bound (f : Tree→Nat) (lim : Nat) (only : ∀ i,f (S i)≤lim) :
      Series (fun i => f (S i))≤2*lim := by
    refine Nat.le_trans (series_le _ _ only) ?_
    rw [series_const]
    exact Nat.mul_le_mul_right lim supply
  have ms (i : Fin 1) : (M.family i).size≤n := by
    have e : i=0 := Fin.ext (by omega)
    subst i
    rw [M.edges,bin_all]
    exact Nat.le_trans (sum_bound Tree.size _ (fun i => of_decide_eq_true (FamilySplit.always p i))) (by omega)
  have mc (i : Fin 1) : (M.family i).coreExcess≤T := by
    have e : i=0 := Fin.ext (by omega)
    subst i
    rw [M.cores,bin_all]
    exact Nat.le_trans (sum_bound Tree.coreExcess _ (fun i => allCore _)) room
  have long (j : Fin (FamilySplit.labels (fun i => !p i)).length) : n/2 < (L j).size :=
    Nat.lt_of_not_ge (of_decide_eq_false (FamilySplit.never p j))
  refine ⟨⟨_,Family.append M.family L,
    (FamilySplit.refinement H p).trans (M.map.append (Refinement.refl L)),?_,?_,?_,?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [append_left_cell] using ms i
    | right i =>
      rw [append_right_cell]
      exact allFit _
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [append_left_cell] using mc i
    | right i =>
      rw [append_right_cell]
      exact Nat.le_trans (allCore _) (by omega)
  · intro i j hi hj
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => exact congrArg (fun k : Fin 1 => k.castAdd _) (Fin.ext (by omega))
      | right j => exact False.elim (Nat.not_le_of_gt (long j) (by simpa only [append_right_cell] using hj))
    | right i => exact False.elim (Nat.not_le_of_gt (long i) (by simpa only [append_right_cell] using hi))
  · rw [Family.total_append,M.total,FamilySplit.total,Family.total_append]

end BHPT.SmallCore
