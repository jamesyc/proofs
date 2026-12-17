module
public import BHPT.PathChestPaidEndpoints

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

variable {I : Earlier A G} {V : LongRows J A}


/-- From each immutable eleven-edge request in D, charge two
four-edge pieces, retaining the newly installed middle endpoints. -/
def outerPairs (D : DBook A L G j q) :=
  (DPair.addresses j q).map fun a => (D.old a.1 a.2 false,D.old a.1 a.2 true)

theorem arms_swap (D : DBook A L G j q) (x : Fin (hostOrder b)) :
    endIncidence x (rosterPairs D.roster) =
      endIncidence x (outerPairs D) + endIncidence x (L.pendingPairs D.pending) := by
  let tips := fun a => ((D.arm a).start,(D.arm a).stop)
  have m : rosterPairs D.roster = (DBook.keys j q).map tips := by
    change ((List.finRange (DBook.keys j q).length).map
      (tips ∘ (DBook.keys j q).get)) = _
    rw [←List.map_map,get_list]
  rw [m,DBook.keys,outerPairs,SideLayout.pendingPairs,DBook.pending]
  induction DPair.addresses j q with
  | nil => rfl
  | cons a T ih =>
    unfold endIncidence at ih ⊢
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    have lt : (tips (a,false)).1 = D.old a.1 a.2 false := rfl
    have ls : (tips (a,false)).2 = L.left.toFun (D.idx a.1 a.2) := rfl
    have rt : (tips (a,true)).1 = L.right.toFun (D.idx a.1 a.2) := rfl
    have rs : (tips (a,true)).2 = D.old a.1 a.2 true := rfl
    rw [lt,ls,rt,rs]
    omega

theorem arm_parity (D : DBook A L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (x : Fin (hostOrder b)) :
    edgeIncidence x (D.paidEdges P)%2 =
      (endIncidence x (outerPairs D) + endIncidence x (L.pendingPairs D.pending))%2 := by
  rw [←arms_swap];exact roster_parity D.roster P x

end BHPT.PathCase.StageG
