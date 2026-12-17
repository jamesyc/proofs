module
public import BHPT.PathCaseAReportEnrollment
public import BHPT.PathCaseANativePinLibrary

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp AtomDecomposition PinSample
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {U D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a n,(M a).marked n=mark a n)
    (pre : BulkSeed.Tests R v)
local notation "V" => BulkSeed.withPathDegree
  (BulkSeed.withSpurParents (BulkSeed.withPathSlots pre mark) mark) mark

variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    (sound : U.Sound) (run : NativeAnchorRun sound p A W)
    {err driftErr C z price : Rat} {L limit : Fin g→Nat} {exp : Nat}
    (X : U.Scaffold v) {Offer : BulkHubOffer B.paint X.hub} (Paint : BulkSelection Offer)
    {hubs : List (Fin v)} {r n a : Nat} (mask : Offer.mask=X.actualPinPool hubs r)
    {q : List (List (Paint.namedStock mask).Copy)}
    (paid : Joint (Paint.namedStock mask).stock q)
local notation "stock" => Paint.namedStock mask
local notation "alloc" => (FrozenHubCopies.allocation (Paint.namedStock mask) paid)

include sound same in
/-- The same selected old injection, same color tape, and same selected
fresh chronology pay the complete four-family signed ledger. -/
theorem path_pay_all_native_reports
    (trim : U.Trim) (body : D=trim.body) (crop : D.Recrop U)
    (early : B.Earlier) (zero : ∀ i,(A.cur.A i).1=0) (names : B.label=Z.cur.label)
    (ready : U.Ready L w v exp z C) (cost : D.Costed w v limit)
    (keep : X.extendsOld (alloc) B.label)
    (peakSlot : B.floor⁻¹*B.amp≤C) (peakEdge : B.floor⁻¹*B.amp^2≤C)
    (oldSlots : B.seed.Passed X (stock) V v z C paid)
    (oldPairs : ∀ i y u,X.Reviewed (stock) paid v z C ⟨i,(B.seed.pathOrdinaryPair mark i y u).raw⟩)
    (freshSlots : ∀ i y,∀ q∈V y,BulkSeed.NewScore ((B.seed.atSlot i y q).onOriginal U) run Z tr U err C)
    (freshPairs : ∀ i y u,BulkSeed.NewScore ((B.seed.pathOrdinaryPair mark i y u).onOriginal U) run Z tr U err C)
    (hs : B.status=BulkGauge.state B.paint Paint.d Paint.k Paint.ω) (ht : B.tape=Paint.σ)
    {b H δ e bill : Rat} {P : LoadProfile v} {Book : RosterJointBook X.hub n a b H P}
    (profile : Offer.profile=Book.pin.O)
    {α : Rat} (writers : List (BulkWriter v α)) (listed : B.Listed writers)
    (Lib : PinLibrary B.paint) (agree : B.library writers=Lib)
    (seen : ∀ q∈Lib.columns K Offer,q.Read B.paint Paint.d Paint.k Paint.ω Paint.σ δ e)
    (aligned : BulkReport.Aligned (B:=B) X Offer (PinFill.cost v a (H+b/2)))
    (b0 : 0≤b) (h1 : 1≤H+b/2) (e0 : 0≤e) (bill0 : 0≤bill)
    (thin : B.Sparse) (Y J₀ D₀ s : Nat)
    (low : ∀ h : X.HostHub,v≤Y*h.val.pins)
    (inc : ∀ u,(rosterIncidence X.hub u).length≤J₀)
    (degree : ∀ h∈X.hub,(oldNeighbors Paint.old h.site).length≤D₀)
    (skel : ∀ j,(Paint.sk j).length≤s) (margin : 0≤Paint.ζ)
    (fee : Paint.limit Y (Paint.guardCap J₀ D₀ s) (3*B.radius)
      B.amp B.floor (H+b/2) e δ (PinFill.cost v a (H+b/2))≤bill)
    (drift : ∀ i kind,let Q := B.pathReport M i kind
      Q.factor≠0 → Box ((Q.pulse.onOriginal U).compensator run tr/(v:Rat)) (6*driftErr))
    (budget0 : 0≤z+6*bill+(err+6*driftErr)) :
    ∀ i kind,(B.pathReport M i kind).Banked (z+6*bill+(err+6*driftErr)) := by
  have old := B.path_reports_selected_old M mark same pre X (stock) paid sound crop early ready cost
    peakSlot peakEdge oldSlots oldPairs
  refine B.path_reports_same_original M trim body crop early zero names run ready cost X (alloc) keep
    peakSlot peakEdge ?_ (B.path_reports_selected_fresh M mark same pre run freshSlots freshPairs) drift budget0
  intro i kind Q live
  exact (B.pathReport M i kind).path_pin_paid_from_library X Paint hs ht profile writers listed Lib agree seen
    mask aligned b0 h1 e0 bill0 thin Y J₀ D₀ s low inc degree skel margin fee ready cost crop paid (old i kind) live

end BHPT.AtomPrep.PinMerge.BulkBoard
