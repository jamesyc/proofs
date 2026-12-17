module
public import BHPT.OldGateMenu

@[expose] public section

/-! Preregister the direct-predecessor test together with every
original pin, mark and clipping test. The remaining physical bill
contains no selected injection or final label. -/
namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble PinSample
open FamilyAnchorState.NativeAnchorRun (loadBits loadMultiple degree_load_bits)
variable {v g K l w n c : Nat} {F : Family g} (S : Stage F K w l v)
    (X : S.uncut.Scaffold v)

variable {P : BulkPaint v g c} (offer : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection offer)
    {Z : List (Fin v)} {r : Nat} (same : offer.mask=X.actualPinPool Z r)
    {D : AtomDecomposition F K} {R : D.Expansion} (J : TipBook R X n)

open PinMerge.FrozenHubCopies

theorem take_all_with_gate
    {α μ τ : Rat} {r' : Nat} {W : Fin g→Nat}
    (G : BulkGround (rosterHome X.hub) r') (I : BulkInk c)
    (supply : InkSupply P I G μ) (pos : 0<μ) (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    (price : S.uncut.RowPrice (S.uncut.tariff []) v v (5*K) (12*v))
    (priced : D.Costed w v W) (l0 : 1≤l) (old : ∀ i,(D i).old=(S.uncut i).old)
    (τ0 : 0<τ) {c₀ : Nat} (cut : sparseCut 4 (5*K) (K*c₀) τ (μ⁻¹*α)≤v)
    (fit : Fits n F) (w0 : 0<w) (k0 : 0<K)
    (hist : SkeletalHistory v g 1)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skel : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (sc : AnchorScale w K v) (big : 16≤v.log2)
    (c0 : 0<c₀) {e δ : Rat} (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mark : 3+2*(P.bank.scale*offer.upper)≤(c₀:Rat))
    (read : ∀ u∈S.degreeColumns X fit J.order offer Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e)
    (seed : BulkSeed R v c) (V : BulkSeed.Tests R v)
    {L : Fin g→Nat} {z C ρ : Rat} {d : Nat}
    (ready : S.uncut.Ready L w v (d+5) z C) (v2 : 2≤v)
    (width : ∀ y,(V y).length≤v^d) (z0 : 0<z)
    (cap : Fin v→Nat) (ε : Rat) (ε0 : 0<ε)
    (gap : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)≤(M.namedStock same).fixedDrift (fun _ _=>1) y)
    (large : ((retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2)
    (T : AnchorTags v g) {C' τ' : Rat} (bound : T.Bounded C') (τ'0 : 0<τ')
    (gateCut : priceLimit 4 24 48 τ' (2*(μ⁻¹*α*C'^3))≤v)
    (other : List (Alarm (M.namedStock same).stock)) (room : (other.map Alarm.cost).sum<9/32) :
    let B := M.namedStock same
    let st := BulkGauge.state P M.d M.k M.ω
    ∃ q,∃ paid : Joint B.stock q,
      seed.Passed X B V v z C paid ∧
      (∀ y,cap y≤(B.allocation paid).incomingDegree y) ∧
      (∀ a∈other,a.signal q=false) ∧
      (∀ y x,
        let T := TipBook.protectedSurvey (D:=D) B.keep y x (fun _=>1)
          (fun _=>⟨by decide,Rat.le_refl⟩) ρ
        B.fixedDrift (J.pinMarkWeight B.keep x) y-ε*(v:Rat)-1<
          J.route.pinned (B.allocation paid) T.q) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) ∧
      (∀ {O E} (A : NativeAnchorState D v O E),
        (∀ i,(A.cur.A i).1=0) → X.extendsOld (B.allocation paid) A.cur.label →
        ∀ f,J.seat.pairBank G P I st M.σ A T f ≤
          J.seat.oldEstimate G P I st M.σ T X B f+
            (v:Rat)^2*(skeletonFee v w (μ⁻¹*α)+τ+τ')) ∧
      ∀ (crop : S.Crops) {O E} (A : FamilyAnchorState (S.result crop) v O E),
        (∀ i,(A.A i).1=0) → X.extendsOld (B.allocation paid) A.label →
        ∀ y,A.measuredWeight (nonhubDegrees (S.result crop)) [y]≤(8+loadMultiple c₀)*v := by
  intro B st
  have price' := group_price ready.original ready.fits ready.nohub ready.few ready.pos big
    [.direct] (by decide)
  let U := J.seat.oldGateMenu G P I st M.σ priced ready.original J.same supply pos α0 rate
    T bound X B price' τ'0 gateCut
  have fee : ((U++other).map Alarm.cost).sum<13/32 := by
    have a : (U.map Alarm.cost).sum≤1/8 :=
      J.seat.old_gate_fee G P I st M.σ priced ready.original J.same supply pos α0 rate
        T bound X B price' τ'0 gateCut big
    rw [List.map_append,List.sum_append]
    exact (show ∀ a b : Rat,a≤1/8→b<9/32→a+b<13/32 by intro a b ha hb;grind) _ _ a room
  obtain ⟨q,paid,src,inc,all,markPaid,ids,bank,deg⟩ := S.take_all_with_pair X offer Q low
    D₀ degree tag M same J G I supply pos α0 rate price priced l0 old τ0 cut
    fit w0 k0 hist bills chron skel sc big c0 e0 e1 d1 mark read seed V (ρ:=ρ) ready v2 width
    z0 cap ε ε0 gap large _ fee
  refine ⟨q,paid,src,inc,fun a h => all _ (List.mem_append_right _ h),markPaid,ids,?_,deg⟩
  intro O E A empty agree f
  have alarm : ∀ a∈U,a.signal q=false := fun a m => all a (List.mem_append_left _ m)
  exact J.seat.pair_bank_before G P I st M.σ priced ready.original J.same supply pos α0 rate T bound
    X B price' τ'0 gateCut paid A empty old agree alarm f (bank A A empty agree T f)

end BHPT.AtomPrep.Decomp.Stage
