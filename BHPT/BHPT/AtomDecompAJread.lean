module
public import BHPT.AtomDecompAJwire

@[expose] public section

/-! After the tape and crop, every actual observation at a true
primary is one of the precommitted guarded columns. No enumeration
of board labels, surviving job lists or tint outcomes occurs. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)
    {p : Rat} (J : List (BulkWriter v p))

noncomputable def library : PinLibrary B.paint where
  ink := B.ink
  roster := B.bank.roster
  reach := B.reach
  ground := B.sparse.ground B.bank.roster B.reach
  floor := B.floor
  positive := B.bank.positive
  small := B.bank.probability
  supply := B.supply
  p := p
  writers := J
  amp := B.amp
  one := B.window.constant

def Listed : Prop := B.p=p ∧ ∀ a,∃ t : TrialBounds (B.cell a).source p,
  (⟨(B.cell a).source,t⟩ : BulkWriter v p)∈J

theorem charge_list (src : B.Listed J) {a} (T : B.Entry a) (fixed : 0<(B.job a).fixed) :
    unitPrice (BulkSeed.rooted (R:=R) T.pivot a) (B.survey.trials a) T.shape ∈
      BulkWriter.table (B.library J).writers K (B.library J).amp T.shape := by
  obtain ⟨e,rows⟩ := src
  subst p
  obtain ⟨t,h⟩ := rows a
  exact BulkWriter.table_mem J K B.amp T.shape (BulkSeed.rooted (R:=R) T.pivot a)
    (B.survey.trials a) h (R.free_le _ _ _ a) fixed (R.free_pos _ _ _ a) T.size B.rate

theorem library_mem (src : B.Listed J) {H : List (HubPlacement v g)}
    (X : BulkHubOffer B.paint H) (h : {h // h∈H})
    {a} (T : B.Entry a) (fixed : 0<(B.job a).fixed) (ok : B.legalPivot T h.val) :
    (T.probe B.supply B.bank.probability h B.amp
      (Rat.le_trans (by decide) B.window.constant) B.rate).column (X.active _ h.property)
      ∈(B.library J).columns K X := by
  rw [B.surveyed h T ok]
  have b := B.gate_of_pivot h T ok
  have rank : T.shape.length≤K := Nat.le_trans (Nat.le_of_eq T.size)
    (R.free_le B.label B.slots B.edges a)
  exact (B.library J).member K X h T.pivot T.leading T.shape b.2 rank
    ⟨_,B.charge_list J src T fixed⟩

end BHPT.AtomPrep.PinMerge.BulkBoard
