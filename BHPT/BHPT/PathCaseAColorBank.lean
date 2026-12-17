module
public import BHPT.PathCaseAPrePinChoice
public import BHPT.PathCaseP3Sample

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkHubOffer
open Coins Nibble PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c} (A : BulkHubOffer P H)

/-- All receipts below are on the same selected native merge and color tape.
No independent call to the old uniform-shore samplers is made. -/
def fromPathHubRows (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) (p q ζ δ e m : Rat)
    (keep : P.keepRate=shoreKeep p q) (p0 : 0<p) (p1 : p≤1) (q0 : 0<q) (q1 : q≤1)
    (ζ0 : 0<ζ) (ζ1 : ζ≤1) (scale : P.bank.scale=inflationPair p q ζ)
    (δsmall : δ≤ζ/8) (esmall : e≤ζ/8) (gain : 1-e≤m)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (mask : A.mask=actualPinMask H old sk Z r)
    (bands : ∀ h∈H,Box ((h.pins:Rat)⁻¹*expectation P.keepRate (allNativePorts v g)
      (P.bank.forecast P.rounds (rosterHubTest h))-(1+ζ)) (ζ/2))
    (rows : ∀ a∈installedRosterOffers H A.active,
      Box (a.unit*P.bank.forecast P.rounds a.line k-
        a.unit*expectation P.keepRate (allNativePorts v g) (P.bank.forecast P.rounds a.line)) δ ∧
      a.unit*(m*P.bank.forecast P.rounds a.line k)-δ≤
        a.unit*(P.bank.selectedHubCount P.rounds d k a.line ω:Rat) ∧
      a.unit*(P.bank.selectedHubCount P.rounds d k a.line ω:Rat)≤a.unit*P.bank.forecast P.rounds a.line k+δ) :
    BulkSelection A where
  d := d
  k := k
  ω := ω
  σ := σ
  p := p
  q := q
  ζ := ζ
  keep := keep
  p0 := p0
  p1 := p1
  q0 := q0
  q1 := q1
  z := by grind
  scale := scale
  old := old
  sk := sk
  Z := Z
  radius := r
  mask := mask
  quota := by
    intro h hm
    let a := rosterHubOffer h (A.active h hm)
    have b := (bands h hm).1
    change -(ζ/2)≤a.unit*expectation P.keepRate (allNativePorts v g)
      (P.bank.forecast P.rounds a.line)-(1+ζ) at b
    have fit := rows a (roster_offer_mem H A.active h hm)
    have remaining : 1-ζ/8≤m := by grind
    exact shared_hub_surplus_pays a ζ δ _ _ m _ ζ0 ζ1 δsmall (by grind) fit.1 remaining fit.2.1
  upper := by
    intro h hm
    let a := rosterHubOffer h (A.active h hm)
    have b := (bands h hm).2
    change a.unit*expectation P.keepRate (allNativePorts v g)
      (P.bank.forecast P.rounds a.line)-(1+ζ)≤ζ/2 at b
    have fit := rows a (roster_offer_mem H A.active h hm)
    change a.unit*(P.bank.selectedHubCount P.rounds d k a.line ω:Rat)≤1+2*ζ
    have f := fit.1.2
    have w := fit.2.2
    grind only

end BHPT.AtomPrep.PinMerge.BulkHubOffer
