module
public import BHPT.PathCFullMarginal
public import BHPT.PathCReceiptPack
public import BHPT.PathCChronologicalEdits

@[expose] public section

/-! The C–G packing consumes a single drawn pairing and its actual C
sweep. The D grid census and E/F support are derived from the same
label tests and the same physical edit bill, not assumed independently. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble
  EFlip NativeSplit Wire Engine ConditionalBanks
variable {c d k b n m t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I} {U : Orders c d k}
  {s : EScale b (U.middle b) (U.pending b) n m t}

variable (J : LaunchDeck L S (U.middle b) (U.pending b) (U.long b) n t)

theorem launch_arm_of_core
    {A : List (Fin (hostOrder b))} {R : List (Fin (hostOrder b)→Bool)}
    {F ξ z uₑ u𝒻 ctr g : Rat} {kₑ r : Nat} {isJ2 : Fin m→Bool}
    (pre : LaunchCore J s A R ξ z uₑ u𝒻 ctr kₑ isJ2)
    (caps : SweepCaps S L r) (z0 : 0≤z) (menu : required J.short.before ⊆ R)
    (stat : Static A L.special I.residual J.short.before J.short.oldAnchors
      (U.pending b) F s.initial ξ g) :
    Arm.Measured J.short F s.initial (radius (2*(2*r)) 0 ξ z) g :=
  preselection pre.live
    (launch_panel S pre.size pre.order pre.err0 pre.density pre.draw caps.host) z0 menu stat

theorem pack_from_c_drawn {u f o a χ z v F p α ξ g uₑ u𝒻 ctr E u₀ d₀ : Rat}
    {A : List (Fin (hostOrder b))} {R : List (Fin (hostOrder b)→Bool)}
    {kₑ r : Nat} {isJ2 : Fin m→Bool}
    (large : U.threshold≤b) (start : BudgetB I) (guests : m≤2*hostOrder b)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (pre : LaunchCore J s A R ξ z uₑ u𝒻 ctr kₑ isJ2)
    (caps : SweepCaps S L r) (z0 : 0≤z) (menu : required J.short.before ⊆ R)
    (stat : Static A L.special I.residual J.short.before J.short.oldAnchors
      (U.pending b) F s.initial ξ g)
    (drawD : Arm.Draw b (U.middle b) (U.pending b) F p (radius (2*(2*r)) 0 ξ z))
    (margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α
      (radius (2*(2*r)) 0 ξ z) g s.initial
      ledger.w width.a width.r v o a χ z ((drawD.excess:Rat)+(drawD.N:Rat)*drawD.ε)
      (((4*drawD.drop:Nat):Rat)+(drawD.N:Rat)*drawD.ε))
    (margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v)
    (x0 : width.before .x=f) (y0 : width.before .y=f)
    (fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
      width.ρ width.κ width.e f (width.before .z) width.r o a χ z)
    (capacity : U.middle b<(U.pending b/4+1)*ledger.r)
    (W : TransportPrices r ξ z E)
    (Esize : ESizeSlack s E)
    (Fsize : LongSlack b (U.long b) U.h U.l u₀ d₀ s.α s.τ s.Δ s.ΔD (70*E))
    (j2Pos : 1+r<kₑ) (jobs : s.Q.jobs=(kₑ:Rat)) (eWeight : uₑ*(b:Rat)=s.w)
    (uLower : u₀≤u𝒻) (dLower : d₀≤s.initial)
    (angles : LaunchAngles J s) :
    Nonempty (Packing b Fam) := by
  have measured := launch_arm_of_core J pre caps z0 menu stat
  have launch := measure_launch_with_angles J s pre caps W Esize Fsize j2Pos jobs eWeight
    uLower dLower angles
  exact pack_from_c_receipt J large start pre.live guests ok budget width ledger measured drawD
    margins margin x0 y0 fit capacity launch

end BHPT.PathCase.StageG.CPanel
