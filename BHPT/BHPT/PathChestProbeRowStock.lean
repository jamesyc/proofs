module
public import BHPT.PathChestProbeOpen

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


def rowTerm (L : SideLayout b) (A : List (Fin j×Fin b))
    (M : Fin j→List (Fin (hostOrder b))) (i : Fin j) (u : Site b) : Bool :=
  match u.1 with
  | .x => vacant L M false i u.2
  | .y => vacant L M true i u.2
  | .z => task A i u.2

def rowWire (D : DBook I L G j q) (u : Site b) :
    Wire (hostOrder b) m (DBook.keys j q).length (Fin j) :=
  match u.1 with
  | .x => Wire.column _ (L.left.toFun u.2) D.guest D.guestInj
  | .y => Wire.column _ (L.right.toFun u.2) D.guest D.guestInj
  | .z => Wire.skip _ _ _ L.special

theorem rowShift (D : DBook I L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (i : Fin j) (u : Site b) :
    rowTerm L D.pending (afterWalls D P) i u =
      (rowTerm L D.pending (freeWalls D) i u && alive P.choices i (rowWire D u)) := by
  rcases u with ⟨c,x⟩
  cases c
  case z => simp [rowTerm,alive,rowWire,Wire.skip]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [rowTerm,initial_mark,final_mark,DBook.afterFree,alive,rowWire,Wire.column,
      Bool.and_eq_true,available_slot,Bool.not_eq_true',decide_eq_false_iff_not]
    all_goals rfl

theorem row_site {u : Site b} {i : Fin j}
    {x : BulkSite (hostOrder b) m (DBook.keys j q).length}
    (h : (rowWire D u).contact i=some x) :
    ∃ s,x=freeSlotToken (DBook.keys j q).length (D.guest i) (FStock.named L s u.2) := by
  rcases u with ⟨c,z⟩
  cases c
  · exact ⟨false,(Option.some.inj h).symm⟩
  · exact ⟨true,(Option.some.inj h).symm⟩
  · exact nomatch h

end BHPT.PathCase.StageG
