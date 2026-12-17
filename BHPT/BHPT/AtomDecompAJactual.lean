module
public import BHPT.AtomDecompAJread

@[expose] public section

/-! Use the actual repaired-law roster as the writer family.
The one universal menu works for all later compatible boards,
with no price premise on unattached atoms. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinColor BulkPattern AtomDecomposition
variable {v g c K n a : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {B : BulkBoard R v c}
    (T : BulkReport B i) (A : U.Scaffold v)
    {X : BulkHubOffer B.paint A.hub} (M : BulkSelection X)
    {b κ L : Rat} {P : LoadProfile v} (W : RosterJointBook A.hub n a b L P)
    (b0 : 0<b) (b1 : b≤1) (m1 : 1≤L)
    (k0 : 0<κ) (gap : κ+5*PinFill.base v a L≤b)

theorem book_listed (laws : Typed (B:=B) A X W b0 b1 m1)
    (rate : B.p=EdgeLaw.Envelope.rate v κ L) :
    B.Listed (W.writers X.order b0 b1 m1 k0 gap) := by
  refine ⟨rate,fun u => ?_⟩
  have t : TrialBounds (B.cell u).source (EdgeLaw.Envelope.rate v κ L) := by
    rw [←rate]
    exact (B.cell u).trials
  exact ⟨t,W.writer_mem X.order b0 b1 m1 k0 gap _ (laws.2 u) t⟩

theorem observed_library {p : Rat} (J : List (BulkWriter v p)) (src : B.Listed J)
    (S : PinLibrary B.paint) (agreement : B.library J=S) {δ e : Rat}
    (seen : ∀ q∈S.columns K X,q.Read B.paint M.d M.k M.ω M.σ δ e)
    (active : T.factor≠0) : T.Observed A M δ e := by
  intro h j w own t mt _ fixed x width
  apply seen
  rw [←agreement]
  exact B.library_mem J src X h _ fixed (T.pivot_free A active h j w own mt width)

theorem observed_book (laws : Typed (B:=B) A X W b0 b1 m1)
    (rate : B.p=EdgeLaw.Envelope.rate v κ L)
    (S : PinLibrary B.paint)
    (agreement : B.library (W.writers X.order b0 b1 m1 k0 gap)=S) {δ e : Rat}
    (seen : ∀ q∈S.columns K X,q.Read B.paint M.d M.k M.ω M.σ δ e)
    (active : T.factor≠0) : T.Observed A M δ e :=
  T.observed_library A M _ (book_listed A W b0 b1 m1 k0 gap laws rate) S agreement seen active

end BHPT.AtomPrep.PinMerge.BulkReport
