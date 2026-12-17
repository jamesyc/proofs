module
public import BHPT.PathChestProbeSites

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


theorem mask_shift (P : List (AtomChoice S)) (a : Fin j) (s : Bool) (i : Fin b) :
    vacant L (kept P owner M) s a i =
      (vacant L M s a i && alive P i (tap L owner n (.mask a s))) := by
  cases yes : owner a with
  | none => simp [vacant,kept,yes,tap,Wire.skip,alive]
  | some t =>
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    simp only [vacant,decide_eq_true_eq,mem_kept P yes,tap,yes,row,alive,available_slot]
    grind only

theorem literal_shift (P : List (AtomChoice S)) (u : Literal b j) (i : Fin b) :
    beforeBit L (GraphRemainder G (P.flatMap AtomChoice.edges)) A
      (kept P owner M) u i =
      (beforeBit L G A M u i && alive P i (tap L owner n u)) := by
  cases u with
  | side p =>
    exact paid_spoke (y:=FStock.named L p.plus) (inj:=(FStock.embed L p.plus).injective)
      P G _ i
  | cross x s =>
    cases s
    · exact paid_spoke (y:=L.left.toFun) (inj:=L.left.injective) P G _ i
    · exact paid_spoke (y:=L.right.toFun) (inj:=L.right.injective) P G _ i
  | mask a s => exact mask_shift P _ _ i
  | task _ => simp [beforeBit,tap,Wire.skip,alive]

theorem panel_result (P : List (AtomChoice S)) :
    (panel S L owner G A M V).actual P =
      (beforeCount L (GraphRemainder G (P.flatMap AtomChoice.edges)) A
        (kept P owner M) V:Rat) := by
  apply actual_filter
  intro i _
  rw [readAlive]
  unfold condition
  induction V with
  | nil => rfl
  | cons u V ih =>
    simp only [List.map_cons,List.all_cons]
    rw [literal_shift,ih]
    grind only

end BHPT.PathCase.StageG
