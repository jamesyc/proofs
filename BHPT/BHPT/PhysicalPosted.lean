module
public import BHPT.PhysicalStart
public import BHPT.AtomAnchorRunShore

@[expose] public section

/-! Draw with the same prefix injection as the protected copy selection.
The three-neighbor tolerance controls both native denominators and
the predictor that later charges direct predecessors. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot Binary

variable {g K w l v c : Nat} {F : Family g} (S : Stage F K w l v)
    (C : S.Crops) (X : S.uncut.Scaffold v)
    {Z : List (Fin v)} {r : Nat} {B : BulkPaint v g c}
    {A : BulkHubOffer B X.hub} (M : BulkSelection A) (same : A.mask=X.actualPinPool Z r)
    {q : List (List (M.namedStock same).Copy)} (paid : PinSample.Joint (M.namedStock same).stock q)
    (hist : SkeletalHistory v g 1)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skel : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (w0 : 0<w) (l0 : 0<l) (K0 : w≤K) (few : g≤2*v)
    {k pair cap b Δ j m c₀ : Nat} (radius : X.bound.radius=r)
    (pin : ∀ y,PinSample.fibreSum (((M.namedStock same).fixedScores (X.pinRow S.linkRates) y).map
      Prod.snd) q≤loadMultiple c₀*v)
    (afford : (8+loadMultiple c₀)*v≤w*(cap+b))
    (charge : topCut w K v+1≤b)
    (rk : 2*k≤r) (pair0 : 0<pair) (cap0 : 0<cap)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤Δ)
    (P : NativeAnchorPaint v g c) {t : Fin c} {s a κ δ e β p α : Rat}
    (H : BulkSnapshot B (P.blockSkeleton X.occupied X.skeletonEdges) t s κ a)
    {z : Fin v} {J : List (BulkWriter v p)}
    (seen : H.Heard (hubIncidence (rosterHome X.hub)) k z J K α δ e
      (BulkGauge.state B M.d M.k M.ω) M.σ)
    (norm : anchorSum P.base=(v:Rat))
    (slot : ∀ i,anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).staticSlot i)≤j)
    (edge : ∀ x,anchorReject ((P.blockSkeleton X.occupied X.skeletonEdges).queryEdge x)≤m)
    (fee : threeError v κ δ e j m≤β)
    (middle : rowLoss v (railWidth v w K l r Δ pair cap b) κ β≤(v:Rat)/2)

include bills chron skel w0 l0 K0 few radius pin afford charge rk pair0 cap0 degree seen norm slot
    edge fee middle in
theorem posted_branch :
    let A₀ := S.freshStart C X ((M.namedStock same).allocation paid) pair cap
    let st := BulkGauge.state B M.d M.k M.ω
    let Q := aux (P.blockSkeleton X.occupied X.skeletonEdges)
    ∃ run : NativeAnchorRun (S.sound C) (2*κ^4/(v:Rat)) A₀ A₀.cur.todo,
      run.Consistent (fun Y=>Y.ShortReady X.hub r pair cap b) (fun Y i h row=>
        row.tags=Q.tags st M.σ ∧
        row.charge=anchorCharge (S.result C) i ((S.result C i).current (Y.cur.A i).1 h)) := by
  intro A₀ st Q
  let D := M.namedStock same
  have start := S.start_sources C X D paid hist bills chron skel w0 K0 A.order pair cap b radius pin afford
  have pairs : cap+b≤railPairs pair cap b*pair := by
    rw [railPairs,Nat.add_mul,Nat.one_mul,Nat.mul_comm ((cap+b)/pair)]
    have h := Nat.div_add_mod (cap+b) pair
    have d := Nat.mod_lt (cap+b) pair0
    omega
  have pos := Rat.natCast_pos.mpr A.order
  have sparse : (unitError κ δ e+((j+2*m:Nat):Rat)*κ/(v:Rat))*(v:Rat)≤β*(v:Rat) := by
    have cnt : j+2*m≤j+3*m := by omega
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (rat_add_le Rat.le_refl
      (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr cnt) H.rate.C0)
          (Rat.le_of_lt (Rat.inv_pos.mpr pos)))) fee) Rat.natCast_nonneg
  refine P.run_short_shore X.hub B.bank A.named B.rounds M.d s H.slotKeep M.k M.ω M.σ
    X.occupied X.skeletonEdges _ (D.allocation paid) (D.allocated_provenance paid)
    H.prepared H.prot A₀ (S.sound C) (S.meetings C) z k r pair cap b Δ
    (railPairs pair cap b) (railHosts v w l cap) j m rk pair0 cap0 start degree pairs
    (S.rail_hosts C w0 l0 few cap0) (fun i x m=>Nat.le_trans (S.rail_charge C i x m) charge)
    κ a (unitError κ δ e) β H.rate.one H.rate.positive H.rate.cap
    (fun y=>⟨H.base y,(H.rate.base y).2⟩) norm H.rate.slot H.rate.direct slot edge sparse
    ?_ H.rate.budget0 (H.rate.allowance _ k) seen.units
  intro i
  exact Rat.le_trans (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (S.rail_width C w0 l0 i)) (Rat.pow_nonneg H.rate.C0))) middle

end BHPT.AtomPrep.Decomp.Stage
