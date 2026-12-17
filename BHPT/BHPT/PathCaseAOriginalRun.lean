module
public import BHPT.PathCaseAOriginalRunRails
public import BHPT.AtomAnchorRunShore

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot Binary
variable {v g K w l c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold v) {Z : List (Fin v)} {r : Nat}
    {B : BulkPaint v g c} {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    (same : A.mask=X.actualPinPool Z r) {q : List (List (M.namedStock same).Copy)}
    (paid : PinSample.Joint (M.namedStock same).stock q)

/-- Prepare the literal chronological run on the original tree decomposition.
The same selected P3 colors and earlier weighted pin payment are carried
through every stop. No trimmed-tree soundness or newly chosen tape is used. -/
theorem path_native_run
    (w0 : 0<w) (l0 : 0<l) (few : g≤2*v)
    (k pair cap b D j m : Nat) (rk : 2*k≤r) (pair0 : 0<pair) (cap0 : 0<cap)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤D)
    (ready : (X.chargedAnchors ((M.namedStock same).allocation paid) r pair cap).ShortReady X.hub r pair cap b)
    (charge : topCut w K v+1≤b)
    (P : NativeAnchorPaint v g c) {ink : Fin c} {s f C δ e β p α : Rat}
    (H : BulkSnapshot B (P.blockSkeleton X.occupied X.skeletonEdges) ink s C f)
    (z : Fin v) (W' : List (BulkWriter v p))
    (heard : H.Heard (hubIncidence (rosterHome X.hub)) k z W' K α δ e
      (BulkGauge.state B M.d M.k M.ω) M.σ)
    (norm : anchorSum P.base=(v:Rat))
    (slot : ∀ i,anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).staticSlot i)≤j)
    (edge : ∀ x,anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).queryEdge x)≤m)
    (fee : threeError v C δ e j m≤β)
    (middle : rowLoss v (pathRailWidth v w K l r D pair cap b) C β≤(v:Rat)/2) :
    let O := (M.namedStock same).allocation paid
    let A₀ := X.chargedAnchors O r pair cap
    let st := BulkGauge.state B M.d M.k M.ω
    let Q := aux (P.blockSkeleton X.occupied X.skeletonEdges)
    ∃ run : NativeAnchorRun S.sound (2*C^4/(v:Rat)) A₀ A₀.cur.todo,
      run.Consistent (fun Y=>Y.ShortReady X.hub r pair cap b) (fun Y i h row=>
        row.tags=Q.tags st M.σ ∧ row.charge=anchorCharge S.D i ((S.D i).current (Y.cur.A i).1 h)) := by
  intro O A₀ st Q
  let D₀ := M.namedStock same
  have pos := Rat.natCast_pos.mpr A.order
  have sparse : (unitError C δ e+((j+2*m:Nat):Rat)*C/(v:Rat))*(v:Rat)≤β*(v:Rat) := by
    have cnt : j+2*m≤j+3*m := by omega
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (rat_add_le Rat.le_refl
      (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr cnt) H.rate.C0)
          (Rat.le_of_lt (Rat.inv_pos.mpr pos)))) fee) Rat.natCast_nonneg
  refine P.run_short_shore X.hub B.bank A.named B.rounds M.d s H.slotKeep M.k M.ω M.σ
    X.occupied X.skeletonEdges _ O (D₀.allocated_provenance paid)
    H.prepared H.prot A₀ S.sound S.meetings z k r pair cap b D
    (railPairs pair cap b) (railHosts v w l cap) j m rk pair0 cap0 ready degree
    (path_run_pair_rooms pair cap b pair0)
    (S.path_run_hosts w0 l0 few cap cap0)
    (fun i x m=>Nat.le_trans (S.path_run_anchor_charge i x m) charge)
    C f (unitError C δ e) β H.rate.one H.rate.positive H.rate.cap
    (fun y=>⟨H.base y,(H.rate.base y).2⟩) norm H.rate.slot H.rate.direct slot edge sparse
    ?_ H.rate.budget0 (H.rate.allowance _ k) heard.units
  intro i
  exact Rat.le_trans (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (S.path_run_rail_width w0 l0 r D pair cap b i))
    (Rat.pow_nonneg H.rate.C0))) middle

end BHPT.AtomPrep.Parity.Program
