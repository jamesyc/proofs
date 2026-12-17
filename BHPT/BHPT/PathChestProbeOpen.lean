module
public import BHPT.PathChestProbeEResult

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {q : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {δ : Role→Rat} {z Δ : Rat}


def freeWalls (D : DBook I L G j q) (a : Fin j) :=
  (List.finRange (hostOrder b)).filter (fun x => !(D.free a x))

def guestOwner (D : DBook I L G j q) (a : Fin j) := some (D.guest a)

theorem initial_mark (s : Bool) (a : Fin j) (x : Fin b) :
    vacant L (freeWalls D) s a x=D.free a (FStock.named L s x) := by
  apply Bool.eq_iff_iff.mpr
  simp [vacant,freeWalls,List.mem_finRange]

theorem final_mark (s : Bool) (a : Fin j) (x : Fin b) :
    vacant L (afterWalls D P) s a x=D.afterFree P a (FStock.named L s x) := by
  apply Bool.eq_iff_iff.mpr
  simp [vacant,afterWalls,List.mem_finRange]

theorem wall_equivalent (a : Fin j) (x : Fin (hostOrder b)) :
    x∈kept P.choices (guestOwner D) (freeWalls D) a ↔ x∈afterWalls D P a := by
  rw [mem_kept P.choices (show guestOwner D a=some (D.guest a) from rfl)]
  simp [freeWalls,afterWalls,DBook.afterFree]

theorem marked_count (V : List (Literal b j)) :
    beforeCount L (D.afterGraph P) D.pending
      (kept P.choices (guestOwner D) (freeWalls D)) V =
    beforeCount L (D.afterGraph P) D.pending (afterWalls D P) V := by
  have e : beforeBit L (D.afterGraph P) D.pending
      (kept P.choices (guestOwner D) (freeWalls D)) =
      beforeBit L (D.afterGraph P) D.pending (afterWalls D P) := by
    funext u i
    cases u with
    | side _ => rfl
    | cross x b => cases b <;> rfl
    | mask a s => simp [beforeBit,vacant,wall_equivalent]
    | task _ => rfl
  rw [beforeCount,beforeCount,e]

end BHPT.PathCase.StageG
