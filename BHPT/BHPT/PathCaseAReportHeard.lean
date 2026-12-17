module
public import BHPT.PhysicalOrderedFees
public import BHPT.PathCaseANativeReportRails

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor BulkSnapshot Decomp
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)
    {P : NativeAnchorPaint v g c} {r d j k l : Nat} {C a s δ e p : Rat} {z : Fin v}

/-- The early Heard receipt already pays every report on the actual
chronological board. The native anchor trial p is not the seat law
parameter B.p: use the actual 2*C^4/v charge for the native run. -/
theorem path_quoted_from_same_heard
    {paint : BulkPaint v g c} {code : Fin c} {home : Name v g→Name v g→Prop}
    {α seatP : Rat} {st : BulkStatus v g} {σ : BulkTape v g c}
    (J : List (BulkWriter v seatP))
    (T : BulkSnapshot paint P code s C a)
    (seen : T.Heard home r z J K α δ e st σ)
    (samePaint : paint=B.paint) (sameInk : code=B.ink.ordinaryEdge)
    (sameHome : home=B.geometry) (sameAmp : α=B.amp)
    (sameSeat : seatP=B.p) (sameTape : σ=B.tape) (sameState : st=B.status)
    (mass : anchorSum P.base=(v:Rat))
    (listed : ∀ u,∃ t : TrialBounds (B.cell u).source seatP,
      (⟨(B.cell u).source,t⟩ : BulkWriter v seatP)∈J)
    (active : ∀ x y,y∉B.gate.banned (.inl x)→P.queryEdge x y=true)
    (slot : ∀ i,anchorReject (P.staticSlot i)≤j)
    (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (cap : ∀ x,(B.gate.banned (.inl x)).length≤l)
    (room : fullError v C δ e j k*(v:Rat)+(d:Rat)*C^4≤(v:Rat)/2) :
    ∀ i,B.AllRows P r d i p (quoteCost v C B.amp δ e d j k l p) := by
  subst paint code home α seatP σ st
  intro i
  have L (u : Fin D.jobs.length) :
      (⟨(B.cell u).source,(B.cell u).trials⟩ : BulkWriter v B.p)∈J :=
    (listed u).choose_spec
  exact B.full_prices seen mass L active (slot i) edge cap room

end BHPT.AtomPrep.PinMerge.BulkBoard
