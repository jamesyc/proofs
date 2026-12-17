module
public import BHPT.PathCMatchedFromB

@[expose] public section

/-! The opposite-pin invoice used for the odd reserve is bounded by
the original measured unordered pair multiplicity at (o,x). It is
not an independent cap assumption on a newly chosen roster. -/
namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (J : OddRow m)
  (same : J.anchored=OddActual.anchored A L.special)

noncomputable def anchoredAddr (i : Fin J.anchored.length) : CropAddress C :=
  ⟨J.roleGuest (.anchored i),(OddActual.uniqueTip A L.special (J.roleGuest (.anchored i))
    (same ▸ (List.get_mem J.anchored i))).1⟩

theorem anchoredAddr_inj {i j} (h : anchoredAddr J same i=anchoredAddr J same j) : i=j :=
  Fin.ext (J.anchorDistinct.eq_of_getElem_eq i.isLt j.isLt (congrArg Sigma.fst h))

theorem opposite_measure (x : Fin (hostOrder b)) :
    column (List.ofFn (fun i => opposite J (L:=L) (A:=A) i
      (fun k => same ▸ (List.get_mem J.anchored k)))) x ≤
    (OddActual.allEnds A).countP (fun e => decide
      ((e.1=L.special ∧ e.2=x) ∨ (e.2=L.special ∧ e.1=x))) := by
  classical
  let F := fun e : CropAddress C => decide
    ((leftEnd A e=L.special ∧ rightEnd A e=x) ∨
      (rightEnd A e=L.special ∧ leftEnd A e=x))
  have map : List.ofFn (anchoredAddr J same) = (List.finRange J.anchored.length).map (anchoredAddr J same) := by
    simp [List.finRange,Function.comp_def]
  have nd : (List.ofFn (anchoredAddr J same)).Nodup := by
    rw [map]
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e =>
      ne (anchoredAddr_inj J same e)))
  have sub : List.ofFn (anchoredAddr J same) ⊆ realAddresses C := fun k _ => real_mem k
  have debit := Work.countP_sub _ _ F nd sub
  rw [OddActual.all_ends_eq]
  have e : OddActual.originalAddresses C = realAddresses C := rfl
  rw [e,List.countP_map]
  refine Nat.le_trans ?_ debit
  unfold column
  rw [map,List.countP_map]
  have h (i : Fin J.anchored.length) :
      (opposite J (A:=A) (L:=L) i (fun k => same ▸ (List.get_mem J.anchored k))==x)=true →
        F (anchoredAddr J same i)=true := by
    let a := anchoredAddr J same i
    have tip : J.roleGuest (.anchored i)∈OddActual.anchored A L.special :=
      same ▸ (List.get_mem J.anchored i)
    let z := OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) tip
    have pin := OddActual.unique_tip_here A L.special (J.roleGuest (.anchored i)) tip
    change OddActual.image A (J.roleGuest (.anchored i)) z=L.special at pin
    intro allowed
    have w := beq_iff_eq.mp allowed
    change (if z.2 then leftEnd A a else rightEnd A a)=x at w
    by_cases z0 : z.2=true
    · have e : z=(z.1,true) := Prod.ext rfl z0
      have right : rightEnd A a=L.special := by
        rw [e] at pin
        exact pin
      have left : leftEnd A a=x := by simpa [z0] using w
      exact decide_eq_true (.inr ⟨right,left⟩)
    · have z0 := Bool.eq_false_iff.mpr z0
      have e : z=(z.1,false) := Prod.ext rfl z0
      have left : leftEnd A a=L.special := by
        rw [e] at pin
        exact pin
      have right : rightEnd A a=x := by simpa [z0] using w
      exact decide_eq_true (.inl ⟨left,right⟩)
  have t : List.ofFn (fun i => opposite J (A:=A) (L:=L) i (fun k => same ▸ (List.get_mem J.anchored k))) =
      (List.finRange J.anchored.length).map (fun i => opposite J (A:=A) (L:=L) i (fun k => same ▸ (List.get_mem J.anchored k))) := by
    simp [List.finRange,Function.comp_def]
  rw [t,List.countP_map,List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro k hk
  exact List.mem_filter.mpr ⟨List.mem_finRange _,h k (List.mem_filter.mp hk).2⟩

end BHPT.PathCase.StageG.OddCatalogue
