module
public import BHPT.AtomBulkFinishRows
public import BHPT.PathCaseRawTests

@[expose] public section

/-! The two P3 observables as genuine frozen-coefficient native
matching watches. The measured object is the paid original marked
endpoint, not an atom proposal or a fake terminal placeholder. -/

namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble

variable {v g j : Nat} {S : Fin j → AtomTemplate v g}

noncomputable def markedHere (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (i : Fin g) (x : Fin v) : Bool := by
  classical
  exact decide (paidMark P mark i x)

theorem markedHere_iff (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (i : Fin g) (x : Fin v) :
    markedHere P mark i x=true ↔
      ∃ (b : Fin j) (z : Fin (S b).free),
        (S b).guest=i ∧ mark b z=true ∧ (P.pick b).atFree z=x := by
  classical
  simp [markedHere,paidMark]

def rowSites (i : Fin g) : List (Fin g × Fin v) :=
  (List.finRange v).map (Prod.mk i)

def colSites (I : List (Fin g)) (x : Fin v) : List (Fin g × Fin v) :=
  I.map (fun i => (i,x))

theorem rowSites_nd (i : Fin g) : (rowSites (v := v) i).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun ne h => ne (congrArg Prod.snd h)))

theorem colSites_nd (I : List (Fin g)) (x : Fin v) (nd : I.Nodup) : (colSites I x).Nodup :=
  List.pairwise_map.mpr (nd.imp (fun ne h => ne (congrArg Prod.fst h)))

noncomputable def pathRowWatch (Q : Graph v) (mark : BulkMark S) (i : Fin g) (x : Fin v) :
    BulkWatch S := slotWatch (rowSites i) (rowSites_nd i) mark
      (fun _ y => indicator (AdjBit Q x y))

noncomputable def pathColWatch (ω : RawAddress v g → Bool) (mark : BulkMark S)
    (I : List (Fin g)) (nd : I.Nodup) (x : Fin v) (Z : List (Fin v)) : BulkWatch S :=
  slotWatch (colSites I x) (colSites_nd I x nd) mark
    (fun i _ => indicator (Z.all (rawAllowed ω i)))

noncomputable def rowMarkedCount (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (Q : Graph v)
    (i : Fin g) (x : Fin v) : Nat :=
  (List.finRange v).countP (fun y => markedHere P mark i y && AdjBit Q x y)

noncomputable def colMarkedCount (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (ω : RawAddress v g → Bool)
    (I : List (Fin g)) (x : Fin v) (Z : List (Fin v)) : Nat :=
  I.countP (fun i => markedHere P mark i x && Z.all (rawAllowed ω i))

private theorem sum_gate {α : Type} (L : List α) (p : α→Prop) [DecidablePred p] (f : α→Bool) :
    (L.map fun x => if p x then indicator (f x) else 0).sum =
      ((L.countP (fun x => decide (p x) && f x)):Rat) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.countP_cons]
    by_cases h : p a
    · cases f a <;> simp [h,indicator,Rat.natCast_add,Rat.add_comm,Rat.zero_add]
    · simp [h,Rat.zero_add]

/-- The paid row count is the literal number of marked images adjacent
to the fixed raw-Q label, after the actual ordinary match/repair. -/
theorem pathRow_paid (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (Q : Graph v)
    (i : Fin g) (x : Fin v) :
    (pathRowWatch Q mark i x).cost P.choices=(rowMarkedCount P mark Q i x:Rat) := by
  classical
  unfold pathRowWatch
  rw [slotWatch_paid]
  unfold rowSites rowMarkedCount
  rw [List.map_map]
  exact sum_gate _ (paidMark P mark i) (AdjBit Q x)

/-- The paid column count tests the actual paid endpoint at x and the
frozen raw guest protection bits at all addressed spectator sites. -/
theorem pathCol_paid (P : PaidOrdinaryAtoms S) (mark : BulkMark S)
    (ω : RawAddress v g → Bool) (I : List (Fin g)) (nd : I.Nodup)
    (x : Fin v) (Z : List (Fin v)) :
    (pathColWatch ω mark I nd x Z).cost P.choices=(colMarkedCount P mark ω I x Z:Rat) := by
  classical
  unfold pathColWatch
  rw [slotWatch_paid]
  unfold colSites colMarkedCount
  rw [List.map_map]
  exact sum_gate _ (fun i => paidMark P mark i x) (fun i => Z.all (rawAllowed ω i))

theorem pathRow_bounded (Q : Graph v) (mark : BulkMark S) (i : Fin g) (x : Fin v) :
    (pathRowWatch Q mark i x).bounded 1 := by
  apply slotWatch_bounded _ _ _ _ _ (by decide)
  intro z _
  cases AdjBit Q x z.2 <;> constructor <;> decide

theorem pathCol_bounded (ω : RawAddress v g → Bool) (mark : BulkMark S)
    (I : List (Fin g)) (nd : I.Nodup) (x : Fin v) (Z : List (Fin v)) :
    (pathColWatch ω mark I nd x Z).bounded 1 := by
  apply slotWatch_bounded _ _ _ _ _ (by decide)
  intro z _
  cases Z.all (rawAllowed ω z.1) <;> constructor <;> decide

theorem pathRow_transfer (P : PaidOrdinaryAtoms S) (mark : BulkMark S) (Q : Graph v)
    (i : Fin g) (x : Fin v) (T : List (AtomChoice S)) (p : Fin T.length → Rat)
    (target round mean : Rat)
    (measured : Box ((pathRowWatch Q mark i x).cost P.choices-(pathRowWatch Q mark i x).mean T p) round)
    (predicted : Box ((pathRowWatch Q mark i x).mean T p-target) mean) :
    Box ((rowMarkedCount P mark Q i x:Rat)-target) (round+mean) := by
  rw [pathRow_paid] at measured
  have e := measured.add predicted
  have eq : (rowMarkedCount P mark Q i x:Rat)-target =
    ((rowMarkedCount P mark Q i x:Rat)-(pathRowWatch Q mark i x).mean T p)+
      ((pathRowWatch Q mark i x).mean T p-target) := by grind
  rwa [←eq] at e

theorem pathCol_transfer (P : PaidOrdinaryAtoms S) (mark : BulkMark S)
    (ω : RawAddress v g → Bool) (I : List (Fin g)) (nd : I.Nodup)
    (x : Fin v) (Z : List (Fin v)) (T : List (AtomChoice S)) (p : Fin T.length → Rat)
    (target round mean : Rat)
    (measured : Box ((pathColWatch ω mark I nd x Z).cost P.choices-
      (pathColWatch ω mark I nd x Z).mean T p) round)
    (predicted : Box ((pathColWatch ω mark I nd x Z).mean T p-target) mean) :
    Box ((colMarkedCount P mark ω I x Z:Rat)-target) (round+mean) := by
  rw [pathCol_paid] at measured
  have e := measured.add predicted
  have eq : (colMarkedCount P mark ω I x Z:Rat)-target =
    ((colMarkedCount P mark ω I x Z:Rat)-(pathColWatch ω mark I nd x Z).mean T p)+
      ((pathColWatch ω mark I nd x Z).mean T p-target) := by grind
  rwa [←eq] at e

end BHPT.PathCase
