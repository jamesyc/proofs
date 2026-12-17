module
public import BHPT.PhysicalActualReserve

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)
  {H j Ld c₀ pair : Nat} {bill err : Rat}
  (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)

local notation "load" => thinLoad v Ld
local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "gsize" => skeletonPerGuest v w K
local notation "oldWidth" => (X.columnCap*gsize)
local notation "V" => (v:Rat)
variable {A β τ η : Rat} {amp : Nat}
local notation "s" => primaryGain τ
local notation "χ" => primaryBits τ
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
open SmallMenu
local notation "collect" => captureCost v shadow χ X.columnCap
variable (D : S.ResidualScale crop X (J:=J) (C:=C) t D₀ α Q
    (A:=A) (β:=β) (τ:=τ) (η:=η) (uPin:=uPin) (amp:=amp) (c₀:=c₀) (Ld:=Ld) (H:=H) (j:=j))

variable (tests : BulkSeed.Tests R v)
   (extra : List (PinSample.Alarm (M.namedStock I.mask).stock))


local notation "degreeY" => ordinaryDegreeRows T t scale protect r α α1 rate cost

local notation "primaryY" => S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag

set_option maxHeartbeats 2400000 in
include D P in
theorem settled_reserve (aligned : M.p=M.q) (plain : ∀ y,(fun _ _=>1)∈tests y)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (wide : ∀ y,(tests y).length+1≤v^exp)
    (large : bulkAlarmCutoff K (exp+5) err C₀≤v)

    (obs : ∀ f∈primaryY,f.Read Stock M.d M.k M.ω M.σ δ e)
    (read : ∀ q∈degreeY,q.Read Stock M.d M.k M.ω M.σ δ e)
    (budget : (extra.map PinSample.Alarm.cost).sum≤3/32)
    (helmet : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v) :
    ∃ fee : Rat, S.PrimarySettlement crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit Q low
      tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair) (err:=err) (bill:=bill) tests extra χ fee ∧
      0<s ∧ α≤(amp:Rat) ∧ 3*s*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v ∧
      BulkBoard.residualFee g v w J.a D₀ oldWidth load collect s α δ e η fee uPin C≤(reserve β v:Rat) ∧
        (reserve β v:Rat)≤β*V := by
  obtain ⟨z₀,scr,mesh,ticket,gain,size,price,limit⟩ := S.primary_reserve crop X T t scale protect
    r D₀ b α α1 rate cap thin offer cost ready fit Q low tag small k u d δ e ε μ M U I P D
  have bought := S.settle_primary crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit Q low
    tag small k u d δ e ε μ M U I P tests extra χ z₀ obs aligned plain feeOne feeTwo history bills chron skelLedger
    wide large scr mesh ticket read budget helmet
  exact ⟨_,bought,gain,D.amplitude,size,price,limit⟩

end BHPT.AtomPrep.Decomp.Stage
