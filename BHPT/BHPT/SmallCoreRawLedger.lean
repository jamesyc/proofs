module
public import BHPT.SmallCoreShortJoin
public import BHPT.SmallCoreHigh

@[expose] public section

namespace BHPT.SmallCore
open Regular

def giantMark (T : Tree) (n spare : Nat) : Bool :=
  (List.finRange T.order).any (fun x => decide (n-spare < T.graph.degree x))

theorem giantMark_true (T : Tree) (n spare : Nat) :
    giantMark T n spare=true ↔ ∃ x,GiantPivot T n spare x := by
  simp [giantMark,List.any_eq_true,GiantPivot]

theorem giantMark_false (T : Tree) (n spare : Nat) :
    giantMark T n spare=false ↔ ∀ x,T.graph.degree x≤n-spare := by
  rw [← Bool.not_eq_true, giantMark_true]
  simp [GiantPivot, Nat.not_lt]

/-- Exact raw §1 receipt. Only the active-plus-giant family enters the
regular allocator, but the original ordinary trees and occurrence map
are retained for the later physical payments. -/
structure RawLedger (F : Family g) (n spare T₀ T : Nat) (ε : Rat) where
  count : Nat
  ordinaryCount : Nat
  regular : Family count
  ordinary : Family ordinaryCount
  marked : Fin count → Bool
  restore : Refinement F (Family.append regular ordinary)
  ledger : Regular.Ledger regular marked n T (totalEdges ordinary) ε
  pivots : ∀ i,marked i=true → ∃ x,GiantPivot (regular i) n spare x
  ordinaryFit : ∀ i,(ordinary i).size≤n
  ordinaryCore : ∀ i,T₀ < (ordinary i).coreExcess
  degreeCap : ∀ i x,(ordinary i).graph.degree x≤n-spare
  ordinaryShort : ∀ i j,(ordinary i).size≤n/2 → (ordinary j).size≤n/2 → i=j

/-- Normalize and reclassify original guests with no premise on the
degrees or shapes of the original exceptional trees. -/
theorem raw_ledger (F : Family g) (n spare c T₀ T : Nat) (ε : Rat)
    (fit : ∀ i,(F i).size≤n) (full : totalEdges F=(2*n+1)*n)
    (activeCore : ∀ k ≤ n, ∀ s, c*s≤k → s≤T₀)
    (room : 2*T₀≤T) (separated : 2*spare≤n)
    (sparse : ((exceptionalMass c F : Nat) : Rat) ≤ ε*(n:Rat)*(n:Rat)) :
    Nonempty (RawLedger F n spare T₀ T ε) := by
  let p := fun i => active c (F i)
  let A₀ := FamilySplit.yes F p
  let U₀ := FamilySplit.no F p
  obtain ⟨A⟩ := normalize_active A₀ n c (fun _ => fit _) (fun i =>
    of_decide_eq_true (FamilySplit.always p i))
  obtain ⟨U⟩ := normalize_unrestricted U₀ n (fun _ => fit _)
  let small := fun i => decide ((U.family i).coreExcess≤T₀)
  let H := FamilySplit.yes U.family small
  let W := FamilySplit.no U.family small
  have wCore (i : Fin _) : T₀ < (W i).coreExcess :=
    Nat.lt_of_not_ge (of_decide_eq_false (FamilySplit.never small i))
  have wShort (i j : Fin _) : (W i).size≤n/2 → (W j).size≤n/2 → i=j := by
    intro hi hj
    exact onNames_get_inj ((List.nodup_finRange _).filter _) (U.atMostOneShort hi hj)
  have hShort (i j : Fin _) : (H i).size≤n/2 → (H j).size≤n/2 → i=j := by
    intro hi hj
    exact onNames_get_inj ((List.nodup_finRange _).filter _) (U.atMostOneShort hi hj)
  obtain ⟨J⟩ := join_short A.family H n T₀ T A.bounded (fun _ => U.bounded _)
    (fun i => activeCore _ (A.bounded i) _ (A.property i))
    (fun i => of_decide_eq_true (FamilySplit.always small i)) (fun _ _ => A.atMostOneShort)
    hShort room
  let q := fun i => giantMark (W i) n spare
  let D := FamilySplit.yes W q
  let O := FamilySplit.no W q
  let R := Family.append J.family D
  let mark : Fin (J.count + (FamilySplit.labels q).length) → Bool := Fin.addCases (fun _ => false) (fun _ => true)
  let elem₀ := (FamilySplit.refinement F p).trans (A.restore.append U.restore)
  let elem₁ := elem₀.trans ((Refinement.refl A.family).append (FamilySplit.refinement U.family small))
  let elem₂ := elem₁.trans (Refinement.appendAssoc A.family H W)
  let elem₃ := elem₂.trans (J.restore.append (FamilySplit.refinement W q))
  let receipt := elem₃.trans (Refinement.appendAssoc J.family D O)
  have dPivot (i : Fin _) : ∃ x,GiantPivot (D i) n spare x :=
    (giantMark_true _ _ _).mp (FamilySplit.always q i)
  have dSize (i : Fin _) : n/2<(D i).size := by
    obtain ⟨x,hx⟩ := dPivot i
    exact giant_size _ _ _ separated hx
  have splitAU := FamilySplit.total F p
  have splitUW := FamilySplit.total U.family small
  have splitDO := FamilySplit.total W q
  have ex : totalEdges U₀=exceptionalMass c F := FamilySplit.no_mass F p Tree.size
  have aMass : totalEdges A.family=totalEdges (FamilySplit.yes F p) := A.edgeMass
  have uMass : totalEdges U.family=exceptionalMass c F := U.edgeMass.trans ex
  change totalEdges H + totalEdges W = totalEdges U.family at splitUW
  change totalEdges D + totalEdges O = totalEdges W at splitDO
  have markedEdges : mass (Regular.marked mark) (sizes R)=totalEdges D := by
    change (((List.finRange (J.count+(FamilySplit.labels q).length)).filter mark).map (sizes R)).sum=_
    rw [DegreeLedger.sum_filter_as_weight]
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    rw [List.ofFn_add,List.sum_append]
    have left : (List.ofFn fun i : Fin J.count => if mark (i.castAdd _)=true then sizes R (i.castAdd _) else 0)
        = (List.ofFn fun _ : Fin J.count => (0:Nat)) := by
      apply congrArg List.ofFn
      funext i
      simp [mark]
    have right : (List.ofFn fun i : Fin (FamilySplit.labels q).length =>
        if mark (i.natAdd J.count)=true then sizes R (i.natAdd J.count) else 0)
        = (List.ofFn fun i => (D i).size) := by
      apply congrArg List.ofFn
      funext i
      simp only [mark,Fin.addCases_right,ite_true,sizes,R,append_right_cell]
    change (List.ofFn fun i : Fin J.count => if mark (i.castAdd _)=true then sizes R (i.castAdd _) else 0).sum +
      (List.ofFn fun i : Fin (FamilySplit.labels q).length => if mark (i.natAdd J.count)=true then sizes R (i.natAdd J.count) else 0).sum = _
    rw [left,right]
    change Series (fun _ : Fin J.count => 0) + totalEdges D = _
    rw [series_const,Nat.mul_zero,Nat.zero_add]
  refine ⟨⟨_,_,R,O,mark,receipt,?_,?_,?_,?_,?_,?_⟩⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i
      induction i using Fin.addCases with
      | left i => dsimp only [sizes,R]; rw [append_left_cell]; exact J.bounded i
      | right i =>
        dsimp only [sizes,R]; rw [append_right_cell]
        exact U.bounded _
    · intro i j hi hj
      change 2*(R i).size≤n at hi
      change 2*(R j).size≤n at hj
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          dsimp only [R] at hi hj
          rw [append_left_cell] at hi hj
          exact congrArg (fun x : Fin J.count => x.castAdd _) (J.short i j (by omega) (by omega))
        | right j =>
          dsimp only [R] at hj
          rw [append_right_cell] at hj
          have h := dSize j
          omega
      | right i =>
        dsimp only [R] at hi
        rw [append_right_cell] at hi
        have h := dSize i
        omega
    · intro i hi
      induction i using Fin.addCases with
      | left i => dsimp only [R]; rw [append_left_cell]; exact J.core i
      | right i => simp [mark,Fin.addCases_right] at hi
    · intro i hi
      induction i using Fin.addCases with
      | left i => simp [mark] at hi
      | right i =>
        dsimp only [sizes,R]; rw [append_right_cell]
        have h := dSize i
        omega
    · dsimp only [R]
      rw [Family.total_append,J.exactMass,
        Nat.add_assoc (totalEdges A.family + totalEdges H) (totalEdges D) (totalEdges O),
        splitDO, Nat.add_assoc (totalEdges A.family) (totalEdges H) (totalEdges W),
        splitUW,uMass,← ex,aMass,splitAU]
      exact full
    · rw [markedEdges,splitDO]
      have h : totalEdges W≤exceptionalMass c F := by omega
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr h) sparse
  · intro i hi
    induction i using Fin.addCases with
    | left i => simp [mark] at hi
    | right i =>
      dsimp only [R]; rw [append_right_cell]
      exact dPivot i
  · intro i
    exact U.bounded _
  · intro i
    exact wCore _
  · intro i x
    exact (giantMark_false _ _ _).mp (FamilySplit.never q i) x
  · intro i j hi hj
    exact onNames_get_inj ((List.nodup_finRange _).filter _) (wShort _ _ hi hj)

end BHPT.SmallCore
