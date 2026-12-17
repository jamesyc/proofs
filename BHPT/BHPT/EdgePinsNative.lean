module
public import BHPT.EdgePinsForecast

@[expose] public section

/-! Simultaneous native old-input selector. It is legal to use
both oriented pin forecasts for every edge of the board built
from this selected paint and pin outcome. -/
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

/-- Use the existing true degree observation to bound the conditional
fare. The atom multiplier is fixed before the host order. In particular
the variance bill no longer contains the growing inverse minimum quota. -/
theorem native_pin_variance {c₀ : Nat}
    {L' : Fin g→Nat} (original : S.uncut.Costed w v L')
    (off : S.uncut.offHubs (S.uncut.tariff []))
    (observed : ∀ y,(M.namedStock same).fixedDrift (S.degreePins X) y≤(c₀:Rat)*(v:Rat)) :
    (M.namedStock same).DriftBasis (X.pinRow (S.uncut.tariff [])) (K*c₀) := by
  let B := M.namedStock same
  have site (i x) : S.uncut.tariff [] i x ≤ 5*K*nonhubDegrees S.uncut i x := by
    by_cases h : x∈(S.uncut i).hubs
    · rw [off i x h];exact Nat.zero_le _
    simp only [tariff,fixed_here original,nonhubDegrees,nonhubWeights,ite_eq_left h]
    exact S.uncut.source_degree original i x
  have row (h : X.HostHub) :
      Series (X.pinRow (S.uncut.tariff []) h)≤5*K*Series (S.degreePins X h) := by
    rw [Orientation.series_map,Orientation.series_map]
    have p := SmallCore.mass_scale (5*K) (S.degreePins X h) (L:=List.finRange h.val.pins)
    unfold SmallCore.mass at p
    rw [←p]
    exact DegreeLedger.sum_map_le _ _ _ (fun j _ => site (X.pinSite h j).1 (X.pinSite h j).2)
  left
  intro y
  have mul : B.fixedDrift (X.pinRow (S.uncut.tariff [])) y≤
      ((5*K:Nat):Rat)*B.fixedDrift (S.degreePins X) y := by
    rw [fixedDrift,fixedDrift,←rat_sum_map_scale]
    apply rat_sum_map_le
    intro h _
    have r := Rat.natCast_le_natCast.mpr (row h)
    rw [Rat.natCast_mul] at r
    have b : 0≤((B.fibre h).bank.length:Rat)⁻¹ := by
      by_cases m : (B.fibre h).bank.length=0
      · rw [m,Rat.natCast_ofNat,Rat.inv_zero];exact Rat.le_refl
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
    rw [←Rat.mul_assoc,←Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right r Rat.natCast_nonneg) b
  apply Rat.le_trans mul
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (observed y) Rat.natCast_nonneg)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat]
  have j := Rat.mul_nonneg (Rat.natCast_nonneg (a:=K))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=c₀)) (Rat.natCast_nonneg (a:=v)))
  grind only

theorem take_all_with_pair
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
    (other : List (Alarm (M.namedStock same).stock)) (room : (other.map Alarm.cost).sum<13/32) :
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
      (∀ {O E} (A Y : NativeAnchorState D v O E),
        (∀ i,(A.cur.A i).1=0) → X.extendsOld (B.allocation paid) A.cur.label →
        ∀ T f,J.seat.pairTagged G P I st M.σ A Y T f ≤
          J.seat.pairForecast G P I st M.σ X B Y T f+
            (v:Rat)^2*(skeletonFee v w (μ⁻¹*α)+τ)) ∧
      ∀ (crop : S.Crops) {O E} (A : FamilyAnchorState (S.result crop) v O E),
        (∀ i,(A.A i).1=0) → X.extendsOld (B.allocation paid) A.label →
        ∀ y,A.measuredWeight (nonhubDegrees (S.result crop)) [y]≤(8+loadMultiple c₀)*v := by
  intro B st
  have credit := S.native_pin_variance X offer M same ready.original price.off
    (S.degree_drift_from_tape X fit J.order offer Q low D₀ degree tag M same e0 e1 d1 mark read)
  let U := J.seat.pairPinMenu G P I st M.σ priced J.same supply pos α0 rate
    X B credit price τ0 cut
  have fee : ((U++other).map Alarm.cost).sum<21/32 := by
    have a : (U.map Alarm.cost).sum<1/4 :=
      J.seat.pair_pin_fee G P I st M.σ priced J.same supply pos α0 rate X B credit price τ0 cut v2
    rw [List.map_append,List.sum_append]
    exact (show ∀ a b : Rat,a<1/4→b<13/32→a+b<21/32 by intro a b ha hb;grind) _ _ a room
  obtain ⟨q,paid,src,inc,all,markPaid,ids,deg⟩ := S.take_all_with_degree X offer Q low
    D₀ degree tag M same J fit w0 k0 hist bills chron skel sc big c0 e0 e1 d1 mark read
    seed V (ρ:=ρ) ready v2 width z0 cap ε ε0 gap large _ fee
  refine ⟨q,paid,src,inc,fun a h => all _ (List.mem_append_right _ h),markPaid,ids,?_,deg⟩
  intro O E A Y empty agree T f
  have alarm : ∀ a∈U,a.signal q=false := fun a m => all a (List.mem_append_left _ m)
  apply J.seat.pair_tagged_forecast G P I st M.σ priced J.same supply pos α0 rate
    X B credit price τ0 cut A empty old paid agree alarm Y T f
  exact S.skeleton_pair X hist l0 bills chron skel f J.v0
    (J.seat.pin_under G P I st M.σ priced J.same supply pos α0 rate f.low f.high)
    (J.seat.pin_under G P I st M.σ priced J.same supply pos α0 rate f.high f.low)
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)

end BHPT.AtomPrep.Decomp.Stage
