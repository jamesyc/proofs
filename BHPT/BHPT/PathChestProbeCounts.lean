module
public import BHPT.PathChestProbeMenus

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}

open BHPT.SmallCore


theorem ray_hit (P : List (AtomChoice S)) (G : Graph v)
    (A : List (Fin v)) (i : Fin v) :
    A.all (AdjBit (GraphRemainder G (P.flatMap AtomChoice.edges)) i) =
      (A.all (AdjBit G i) && (term (rays g j A) i).all (available P)) := by
  rw [readAlive]
  unfold rays
  induction A with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.all_cons,List.all_cons,List.all_cons,ih,ray_point P G i x]
    grind only

theorem menu_literal (P : List (AtomChoice S)) (G : Graph v)
    (good : Fin v→Bool) (A : List (Fin v)) :
    (menu S G good A).actual P =
      ((PathMenu.eligible (GraphRemainder G (P.flatMap AtomChoice.edges))
          (k:=0) (fun _ => good) 0 A).length:Rat) := by
  unfold menu PathMenu.eligible
  rw [← List.countP_eq_length_filter]
  apply actual_filter
  intro i _
  rw [ray_hit,Bool.and_assoc]

theorem read_menu (P : PaidOrdinaryAtoms S) (G : Graph v)
    (good : Fin v→Bool) (A : List (Fin v)) {z : BulkSite v g j→Rat} {Δ : Rat}
    (r : Read (menu S G good A) P z Δ) :
    Box (((PathMenu.eligible (GraphRemainder G (P.choices.flatMap AtomChoice.edges))
          (k:=0) (fun _ => good) 0 A).length:Rat) - (menu S G good A).score z)
          (Δ*(v:Rat)) := by
  unfold Read at r
  rwa [menu_literal] at r

end Wire


end BHPT.PathCase.StageG
