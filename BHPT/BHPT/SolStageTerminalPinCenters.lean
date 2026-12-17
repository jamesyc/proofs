module
public import BHPT.PhysicalPrimaryResidual
public import BHPT.SolFarPinCenters

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {g K w l n : Nat} {F : Family g}
    (S : Stage F K w l (hostOrder n)) (crop : S.Crops) (X : S.uncut.Scaffold (hostOrder n))
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank (hostOrder n) g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : ((hostOrder n):Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w (hostOrder n) L) (ready : S.uncut.Ready L' w (hostOrder n) (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,(hostOrder n)≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin (hostOrder n)) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)

open SmallMenu PinSample
include U in
/-- Both actual injection forecast centers from the one Stage's retained paint reads. -/
theorem terminal_pin_centers {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (h : Nat) (ζsmall : C.ζ≤1/2)
    (pinPaint : ∀ Y∈T.weightedPinPaintMenu a a0 a1 tag D₀ cap offer.unique h,
      Y.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e) :
    let paint := T.colors.bulkPaint t scale protect
    let st := BulkGauge.state paint M.d M.k M.ω
    let raw := rawTerminalSlots paint st M.σ 1
    let geo := rawTerminalGraph paint st M.σ 1
    let frozen := M.namedStock I.mask
    let v := hostOrder n
    let guest := skeletonPerGuest v w K
    let oldWidth := X.columnCap*guest
    (∀ y z,¬Within (hubIncidence (rosterHome X.hub)) (h+h) (.inl y) (.inl z)→
      Box (frozen.signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a raw y z) h j x)-J.pinGoal (T.dMean a y z))
       (2*C.ζ*(g:Rat)+(v:Rat)*(3*δ+(2*paint.bank.scale*offer.upper)*e+
          (X.hub.length:Rat)*(v:Rat)⁻¹*(1/((2^t:Nat):Rat)))+
          BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y)) ∧
    (∀ i z,¬Within (hubIncidence (rosterHome X.hub)) (h+h) (.inr i) (.inl z)→
      Box (frozen.signedSourceMean (fun h j x=>J.route.pinPart (T.sTask a geo i z) h j x)-J.pinGoal (T.sMean a i z))
       (4*C.ζ*(v:Rat)+(v:Rat)*(3*δ+(2*paint.bank.scale*offer.upper)*e+
          ((TipBook.Tape.slotPinHubs X i).length:Rat)*(1/((2^t:Nat):Rat)))+
          J.M*(2*C.ε*C.stock⁻¹*(v:Rat)+1+(M.guardCap D₀ oldWidth guest:Rat)))) :=
  T.far_pin_centers t scale protect a a0 a1 tag D₀ cap offer M I.mask h C.ζ U.excess
    C.ζ0 ζsmall (1-C.ρ) rfl
    (by have p := protect; grind only) (by have p := C.ρ0; grind only)
    scale I.profile J.M (Rat.le_trans (by decide) J.m1)
    (fun x y=>by rw [I.profile]; exact J.book.pin.absolute x y)
    I.room (native_ideal_symm J.book T.colors T.stock_exact)
    (X.columnCap*skeletonPerGuest (hostOrder n) w K) (skeletonPerGuest (hostOrder n) w K)
    (fun q _=>by rw [U.skeleton,I.old]; exact X.physical_skeleton_degree _ S.uncut_skeleton_small q.site)
    (fun i=>by rw [U.occupation,I.occupied,Scaffold.occupied,List.length_map]; exact S.uncut_skeleton_small i)
    δ e I.e0 pinPaint

end BHPT.AtomPrep.Decomp.Stage
