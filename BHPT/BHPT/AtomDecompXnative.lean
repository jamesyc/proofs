module
public import BHPT.AtomDecompXmask

@[expose] public section

/-! This is the literal exceptional term of the signed role
comparison. The mask is evaluated only on the prescribed targets
of the given pattern, including the one-position case. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge Binary Nibble BulkPattern
variable {g K v c r : Nat} {F : Family g} {D : AtomDecomposition F K}
    (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    {H : List (HubPlacement v g)} {G : SparsePalette v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {a : Fin D.jobs.length}
    {L : BulkLocal (R.table label s e a) P I (rosterHome H) r p ρ}

theorem native_mask (T : BulkDemand L (G.ground H r) st σ)
    (root : L.root=R.rooted label s e a) :
    R.lostBy label (G.ground H r) a (pins T.shape)=false ↔
      T.past (R.prior label a) ∧ T.future := by
  rw [R.lostBy_false label s e,BulkDemand.past,BulkDemand.future,root]

theorem native_miss (T : BulkDemand L (G.ground H r) st σ)
    (root : L.root=R.rooted label s e a)
    (h : ¬(T.past (R.prior label a) ∧ T.future)) :
    ∃ y∈pins T.shape,R.lost (D.job a).1 (label (D.job a).1)
      (nearAt (G.ground H r)) y a := by
  have d := R.native_mask label s e T root
  have b : R.lostBy label (G.ground H r) a (pins T.shape)=true := by
    cases u : R.lostBy label (G.ground H r) a (pins T.shape)
    · exact False.elim (h (d.mp u))
    · rfl
  exact R.lostBy_upper label _ _ _ b

theorem native_proximity (T : BulkDemand L (G.ground H r) st σ)
    (root : L.root=R.rooted label s e a) (width ceiling : Rat) :
    width*T.proximity (R.prior label a) ceiling=
      if R.lostBy label (G.ground H r) a (pins T.shape) then width*ceiling else 0 := by
  have d := R.native_mask label s e T root
  rw [BulkDemand.proximity]
  cases u : R.lostBy label (G.ground H r) a (pins T.shape) with
  | false => simp [d.mp u]
  | true =>
    have no : ¬(T.past (R.prior label a) ∧ T.future) := fun h => by
      have t := d.mpr h
      rw [u] at t; cases t
    simp [no]

end BHPT.AtomPrep.AtomDecomposition.Expansion
