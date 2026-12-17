module
public import BHPT.PathChestSlotOld
public import BHPT.PathChestSignedCenter

@[expose] public section

/-! The parity needed by the quota switch is a cut consequence of
the original obligations, not a parity test imposed on a later
favorable draw. The seed seven-words may be arbitrary. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep EFlip

variable {v : Nat}

theorem side_parity (s : Fin v→Bool) (z : Bool) {f g : Fin v→Int}
    (par : ∀ x,f x %2=g x %2) : sideSum s f z%2 = sideSum s g z%2 := by
  unfold sideSum
  induction sideList s z with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    have := par a
    omega

theorem side_vertex (s : Fin v→Bool) (z : Bool) (y : Fin v) :
    sideSum s (fun x => (point x y:Int)) z = pointBit (s y) z := by
  have h : (fun x => (point x y:Int)) = (fun x => if x=y then (1:Int) else 0) := by
    funext x
    unfold point
    split <;> rfl
  rw [h,side_one]; rfl

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

theorem e_end_parity :
    sideSum E.side (fun x => (endIncidence x (rosterPairs E.roster):Int)) false %2 =
      (7*(t:Int)-E.debit false-E.debit true)%2 := by
  change sideSum E.side (fun x => (endIncidence x
    ((List.finRange t).map (fun a => (E.start a,E.stop a))):Int)) false % 2 = _
  rw [show (t:Int)=((List.finRange t).length:Int) from congrArg Nat.cast List.length_finRange.symm]
  unfold EBook.debit endIncidence
  induction List.finRange t with
  | nil => simp [sideSum,empty_total]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add]
    rw [side_add,side_add,side_vertex,side_vertex]
    have st : E.side (E.start a)=(E.word a).a0 := E.startSide a
    have en : E.side (E.stop a)=(E.word a).a7 := E.stopSide a
    rw [st,en]
    have h := cross_parity (E.word a)
    have z (p q : Bool) :
        (pointBit p false+pointBit q false)%2 = if p=q then 0 else 1 := by
      cases p <;> cases q <;> decide
    have r := z (E.word a).a0 (E.word a).a7
    omega

end BHPT.PathCase.StageG
