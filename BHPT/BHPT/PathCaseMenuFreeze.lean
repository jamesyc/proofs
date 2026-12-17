module
public import BHPT.PathCaseMenuPricing
public import BHPT.PathCasePieceSchedule

@[expose] public section

/-! Fixed-role variants of the same genuine complete table: no new
round of random choices and no empty-slot assumption. -/
namespace BHPT.PathCase.PathEnumeration.Schedule
open BHPT.SmallCore BHPT.Coins

variable {u v : Nat} {F : Graph u} {G : Graph v} {W : Fin u→List (Fin v)}

def freeze (T : Schedule F G W) (L : List (Fin u×Fin v))
    (owns : L.map Prod.fst⊆T.next) (legal : Good F G W (L++T.fixed)) : Schedule F G W where
  next := Hall.without T.next (L.map Prod.fst)
  fixed := L++T.fixed
  legal := legal
  positions := by
    have sub : (L.map Prod.fst).Nodup := by
      have d := legal.uniqueSource
      rw [List.map_append] at d
      exact (List.nodup_append.mp d).1
    have p := Hall.perm_without (List.nodup_append.mp T.positions).1 sub owns
    rw [List.map_append,←List.append_assoc]
    exact ((List.perm_append_comm.trans p).append_right _).nodup_iff.mpr T.positions
  complete := by
    intro a
    rcases List.mem_append.mp (T.complete a) with h|h
    · by_cases s : a∈L.map Prod.fst
      · exact List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_left _ s)
      · exact List.mem_append_left _ (Hall.mem_without.mpr ⟨h,s⟩)
    · exact List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_right _ h)

theorem freeze_reorder (T : Schedule F G W) (L : List (Fin u×Fin v))
    (owns : L.map Prod.fst⊆T.next) (legal : Good F G W (L++T.fixed)) :
    T.next.Perm ((T.freeze L owns legal).next++L.map Prod.fst) := by
  have nd : (L.map Prod.fst).Nodup := by
    have d := legal.uniqueSource
    rw [List.map_append] at d
    exact (List.nodup_append.mp d).1
  exact (Hall.perm_without (List.nodup_append.mp T.positions).1 nd owns).symm.trans List.perm_append_comm

private theorem divide_cancel_common (a b c d : Rat) (c0 : 0<c) (b0 : 0<b) (d0 : 0<d) :
    (a*c)/(b*(c*d)) = a/(b*d) := by
  have e : (0:Rat)<b*d := Rat.mul_pos b0 d0
  have f : 0<b*(c*d) := Rat.mul_pos b0 (Rat.mul_pos c0 d0)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ f
  all_goals rw [show b*(c*d)=(b*d)*c by grind]
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos e c0)),←Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt e)]
    exact Rat.le_refl
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos e c0)),←Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt e)]
    exact Rat.le_refl

theorem uniform_frozen_price (T : Schedule F G W) (L : List (Fin u×Fin v))
    (owns : L.map Prod.fst⊆T.next) (legal : Good F G W (L++T.fixed))
    (nd : ∀ a,(W a).Nodup) (w : Fin u→Rat) (d : Edge u→Rat) (l h : Rat)
    (l0 : 0<l) (h0 : 0<h)
    (A : Pricing T w d l h) (B : Pricing (T.freeze L owns legal) w d l h)
    (nonempty : 0<l^T.next.length*model (price F w d) T.next (T.fixed.map Prod.fst))
    (rest : 0<model (price F w d) (T.freeze L owns legal).next
      ((T.freeze L owns legal).fixed.map Prod.fst))
    (forced : 0<(L.map fun a => w a.1).prod*((exposed F (L.map Prod.fst)
      (T.fixed.map Prod.fst)).map d).prod) :
    let e := (L.map fun a => w a.1).prod*((exposed F (L.map Prod.fst) (T.fixed.map Prod.fst)).map d).prod
    l^(T.freeze L owns legal).next.length/(h^T.next.length*e)≤
      T.uniform (fun R => L.all fun p => decide (R.toFun p.1=p.2)) ∧
    T.uniform (fun R => L.all fun p => decide (R.toFun p.1=p.2))≤
      h^(T.freeze L owns legal).next.length/(l^T.next.length*e) := by
  have bound := uniform_projection T (T.freeze L owns legal) L rfl (T.freeze_reorder L owns legal)
    nd w d l h A B nonempty (Rat.mul_pos (Rat.pow_pos l0) rest)
  simp only [divide_cancel_common _ _ _ _ rest (Rat.pow_pos h0) forced,
    divide_cancel_common _ _ _ _ rest (Rat.pow_pos l0) forced] at bound
  exact bound

end BHPT.PathCase.PathEnumeration.Schedule

namespace BHPT.PathCase.Piece
open PathEnumeration

private def frozenRank (k : Nat) (A : List (Fin (k+1))) : Nat :=
  (exposed (PathMenu.line k) A [0,Fin.last k]).length

/-- The three D slots and their two ordered interior edge cylinders. -/
theorem four_role_ranks :
    ([1,2,3] : List (Fin 5)).map (fun a => frozenRank 4 [a])=[1,0,1] ∧
    ([[1,2],[2,3]] : List (List (Fin 5))).map (frozenRank 4)=[2,2] := by decide

/-- The six E slots and five interior edge cylinders. Only the first
and last adjacent pairs also force an exterior-to-interior edge. -/
theorem seven_role_ranks :
    ([1,2,3,4,5,6] : List (Fin 8)).map (fun a => frozenRank 7 [a])=[1,0,0,0,0,1] ∧
    ([[1,2],[2,3],[3,4],[4,5],[5,6]] : List (List (Fin 8))).map (frozenRank 7)=[2,1,1,1,2] := by decide

end BHPT.PathCase.Piece
