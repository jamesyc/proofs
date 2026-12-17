module
public import BHPT.PathCaseAOriginalTax
public import BHPT.PathCaseAOrigSelectPeak

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun
open AtomDecomposition BulkSnapshot
variable {v g K w l c : Nat} {F : Family g} {W : Batch F} (S : Program W K w l v)
    (X : S.D.Scaffold v) {Z : List (Fin v)} {r : Nat}
    {B : BulkPaint v g c} {A : BulkHubOffer B X.hub} (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    {D : AtomDecomposition W.family K} (R : D.Expansion)

local notation "O" => (FrozenHubCopies.allocation (M.namedStock same) paid)
local notation "st" => (BulkGauge.state B M.d M.k M.ω)

set_option maxHeartbeats 1400000 in
/-- Given the single native old injection, generate the true original run
and choose exactly one chronology. Its source alarms, census (including
degree), strict charge cap, and arbitrary predeclared companion alarms
all clear on that chronology. -/
theorem path_choose_native_fresh_with_peak
    (w0 : 0<w) (l0 : 0<l) (few : g≤2*v)
    (k pair hostCap b D₀ j m : Nat) (rk : 2*k≤r) (pair0 : 0<pair) (cap0 : 0<hostCap)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (startReady : (X.chargedAnchors O r pair hostCap).ShortReady X.hub r pair hostCap b)
    (charge : topCut w K v+1≤b)
    (P : NativeAnchorPaint v g c) {ordinary : Fin c} {s f C δ e β p α : Rat}
    (H : BulkSnapshot B (P.blockSkeleton X.occupied X.skeletonEdges) ordinary s C f)
    (z : Fin v) (writers : List (BulkWriter v p))
    (heard : H.Heard (hubIncidence (rosterHome X.hub)) k z writers K α δ e st M.σ)
    (norm : anchorSum P.base=(v:Rat))
    (slot : ∀ i,anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).staticSlot i)≤j)
    (edge : ∀ x,anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).queryEdge x)≤m)
    (fee : threeError v C δ e j m≤β)
    (middle : rowLoss v (pathRailWidth v w K l r D₀ pair hostCap b) C β≤(v:Rat)/2)
    (ink : BulkInk c) (laws : Fin D.jobs.length→EdgeLaw v)
    (trials : ∀ t,TrialBounds (laws t) p)
    (V : BulkSeed.Tests R v) (mark : Fin D.jobs.length→Nat→Bool)
    {L L' : Fin g→Nat} {exp : Nat} {price err τ Γ : Rat}
    (ready : S.D.Ready L' w v (exp+5) price Γ)
    (wide : ∀ y,(V y).length+1≤v^exp) (e0 : 0<err)
    (large : bulkAlarmCutoff K (exp+5) err Γ≤v)
    (cost : D.Costed w v L) (dom : D.Recrop S.D)
    (primary : S.D.RowPrice (S.D.tariff []) v v (5*K) (12*v))
    (direct : S.D.RowPrice (S.D.tariff [.direct]) v (v*v) 24 48)
    (c₀ : Nat) (terms : DegreeTerms S.D v c₀ (2*C^4/(v:Rat)))
    (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2) (τ0 : 0<τ)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3))≤v)
    (v2 : 2≤v)
    (initial : ∀ y,w*labelMultiplicity (X.initialCharges O) y≤(8+loadMultiple c₀)*v)
    (solvent : (8+loadMultiple c₀)*v+taxLimit v c₀≤w*hostCap) :
    let start := X.chargedAnchors O r pair hostCap
    let P' := P.blockSkeleton X.occupied X.skeletonEdges
    let tags := (aux P').tags st M.σ
    let bound := H.bounded st M.σ
    let seed := X.pathPriorSeed R A M ink r p laws trials
    let prob := 2*C^4/(v:Rat)
    ∀ extra : (N : NativeAnchorRun S.sound prob start start.cur.todo)→List N.Alarm,
      (∀ N,((extra N).map Alarm.cost).sum≤1/2) →
      ∃ N : NativeAnchorRun S.sound prob start start.cur.todo,∃ Y tr,∃ _hit : N.Reaches Y tr,
        N.Consistent (fun Q=>Q.ShortReady X.hub r pair hostCap b) (fun Q i h row=>
          row.tags=tags ∧ row.charge=anchorCharge S.D i ((S.D i).current (Q.cur.A i).1 h)) ∧
        Y.ShortReady X.hub r pair hostCap b ∧ X.extendsOld O Y.cur.label ∧
        PaintedNew (aux P') st M.σ Y ∧ (∀ y,labelMultiplicity Y.cur.S.charges y<Y.cur.S.hostCap) ∧
        (∀ i y,∀ a∈BulkSeed.withPathDegree V mark y,BulkSeed.NewScore ((seed.atSlot i y a).onOriginal S.D) N Y tr S.D err Γ) ∧
        (∀ i y u,BulkSeed.NewScore ((seed.atEdge i y u).onOriginal S.D) N Y tr S.D err Γ) ∧
        (∀ a∈N.originalLowerMenu R cost ready.original dom primary direct k X.hub tags bound
          start.cur.todo_balanced terms.lawful terms.rate τ0 lh ld,a.fail Y tr=false) ∧
        (∀ a∈extra N,a.fail Y tr=false) := by
  intro start P' tags bound seed prob extra ex
  obtain ⟨N,rule⟩ := S.path_native_run X M same paid w0 l0 few k pair hostCap b D₀ j m rk pair0 cap0
    degree startReady charge P H z writers heard norm slot edge fee middle
  let tax := S.pathTaxMenu N start.cur.todo_balanced terms few w0 l0 sc cheap
  have taxCost := S.path_tax_menu_cost N start.cur.todo_balanced terms few w0 l0 sc cheap
  have rawCost : ((tax++extra N).map Alarm.cost).sum<3/4 := by
    rw [List.map_append,List.sum_append]
    have h := ex N
    apply Rat.not_le.mp
    intro bad
    exact (by decide +kernel : ¬(3/4:Rat)≤1/16+1/2)
      (Rat.le_trans bad (rat_add_le (Rat.le_of_lt taxCost) h))
  obtain ⟨Y,tr,hit,rows,pairs,src,ok⟩ :=
    seed.select_source_and_census_with_peak V mark N start.cur.todo_balanced ready wide e0 large cost ready.original
      dom primary direct X.hub tags bound terms.lawful terms.rate τ0 lh ld (tax++extra N) rawCost v2
  have plain : PaintedNew (aux P') st M.σ start := ⟨fun _ _ m=>False.elim (List.not_mem_nil m),
    fun _ m=>False.elim (List.not_mem_nil m)⟩
  obtain ⟨live,old,painted⟩ := X.path_reached_frame O N hit (aux P') st M.σ pair hostCap b rule (fun _ _ _=>rfl) plain
  have startExact := X.initial_charge_exact O r pair hostCap
  have closed := S.path_tax_no_full_hosts N start.cur.todo_balanced terms few w0 l0 sc cheap
    initial startExact (live.2.2.2.2.2.2.symm ▸ solvent) live.1.stocks
    (fun a m=>ok a (List.mem_append_left _ m))
  exact ⟨N,Y,tr,hit,rule,live,old,painted,closed,rows,pairs,src,
    fun a m=>ok a (List.mem_append_right _ m)⟩

end BHPT.AtomPrep.Parity.Program
