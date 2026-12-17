module
public import BHPT.PathCLaunchReadout

@[expose] public section

/-! Complete the literal C sweep by D/E/F/G. The geometry is derived
from the shared permutation and paid crop lists. Keep the C draw's
absolute error z separate from the D route coefficient dZ. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble
  Engine ConditionalBanks CPrecharge EFlip NativeSplit Wire
variable {c d k b n m t : Nat}
variable {U : Orders c d k}
def cOccurrence (b : Nat) := 2*oddRadius (hostOrder b)
def cArmRadius (b : Nat) (ξ z : Rat) := radius (2*(2*cOccurrence b)) 0 ξ z

structure AfterCRates (U : Orders c d k)
    (s : EScale b (U.middle b) (U.pending b) n m t)
    (z ξ ξD ξ₁ : Rat) (kₑ : Nat) (uₑ u𝒻 : Rat) where
  u : Rat
  f : Rat
  o : Rat
  a : Rat
  χ : Rat
  dZ : Rat
  v : Rat
  F : Rat
  p : Rat
  α : Rat
  center : Rat
  E : Rat
  u₀ : Rat
  d₀ : Rat
  ok : s.Permitted
  budget : s.Accuracy (U.errors b) u (tolerance b U.K)
  width : DWidth U s u
  ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD
  drawD : Arm.Draw b (U.middle b) (U.pending b) F p (cArmRadius b ξ z)
  margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α
    (cArmRadius b ξ z) center s.initial ledger.w width.a width.r v o a χ dZ
    ((drawD.excess:Rat)+(drawD.N:Rat)*drawD.ε)
    (((4*drawD.drop:Nat):Rat)+(drawD.N:Rat)*drawD.ε)
  margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v
  x0 : width.before .x=f
  y0 : width.before .y=f
  fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
    width.ρ width.κ width.e f (width.before .z) width.r o a χ dZ
  capacity : U.middle b<(U.pending b/4+1)*ledger.r
  transport : TransportPrices (cOccurrence b) ξ z E
  Esize : ESizeSlack s E
  Fsize : LongSlack b (U.long b) U.h U.l u₀ d₀ s.α s.τ s.Δ s.ΔD (70*E)
  j2Pos : 1+cOccurrence b<kₑ
  jobs : s.Q.jobs=(kₑ:Rat)
  eWeight : uₑ*(b:Rat)=s.w
  uLower : u₀≤u𝒻
  dLower : d₀≤s.initial
  ξ0 : 0≤ξ
  z0 : 0≤z
  density : 0≤s.initial ∧ s.initial≤1
  graphFee : ξD≤ξ
  rowFee : ((11+6*cOccurrence b:Nat):Rat)+ξD≤ξ
  guestFee : ((8*(2*cOccurrence b):Nat):Rat)+ξD≤ξ
  nearFee : ((2*(1+cOccurrence b):Nat):Rat)+ξD≤ξ
  pinFee : ((2*cOccurrence b+2*(2*cOccurrence b):Nat):Rat)+ξD≤ξ
  starPrice : z+(ξ₁+((2*oddRadius (hostOrder b):Nat):Rat))/2≤s.jerr
  diagPrice : (b:Rat)*(z+(ξ₁+((2*oddRadius (hostOrder b):Nat):Rat))/2)≤s.ε

variable {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
variable {dOwner : Fin (U.middle b)→Fin m} {fOwner : Fin (U.long b)→Fin m}
  {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)} {z : Rat}

theorem paid_from_C_launch
    (D : OddLaunchDraw S o raw dOwner fOwner z) (P : PaidLaunch S D.layout)
    (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw)
    (s : EScale b (U.middle b) (U.pending b) (unpaidLong P.done fOwner).length m (unpaidSeven P.done).length)
    {ξ ξD ξ₁ uₑ u𝒻 cₑ : Rat} {kₑ : Nat} {isJ2 : Fin m→Bool}
    (A : AfterCRates U s z ξ ξD ξ₁ kₑ uₑ u𝒻)
    (large : U.threshold≤b) (bn : 1≤b) (start : BudgetB I) (guests : m≤2*hostOrder b)
    (base : LaunchReads I o raw fOwner isJ2 kₑ ξ s.initial uₑ u𝒻 cₑ s.Q.Y s.Q.Z s.scatter)
    (baseD : RawDTests (oddPalette o) o I.residual (fun i=>raw (dOwner i))
      (originalDPins R.launch) (U.pending b) A.F s.initial ξD A.center)
    (dLengths : ∀ i a,lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11)
    (special : ∀ a,startAt I a=o∨stopAt I a=o→a∈S.before)
    (rawLong : ∀ x≠o, Near (endIncidence x (allLongPairs R.launch):Rat) (2*s.long) ξ₁)
    (oldCap : ∀ x≠o,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b)) :
    Nonempty (PaidCrops I) := by
  have pre := launch_core_from_actual D P R s bn A.ξ0 A.density base
  have menu := d_menu_from_actual D R P.before P.paid P.bills P.onlySeven dLengths
  have stat := baseD.pay_original_pins R.launch P.caps
    A.graphFee A.rowFee A.guestFee A.nearFee A.pinFee
  have measured := launch_arm_of_core R.launch pre P.caps A.z0 menu stat
  have angles := launch_angles_from_actual D P R s special rawLong oldCap A.starPrice A.diagPrice
  have launch := measure_launch_with_angles R.launch s pre P.caps A.transport A.Esize A.Fsize
    A.j2Pos A.jobs A.eWeight A.uLower A.dLower angles
  exact paid_from_c_receipt R.launch large start P.live guests A.ok A.budget A.width A.ledger
    measured A.drawD A.margins A.margin A.x0 A.y0 A.fit A.capacity launch

theorem pack_from_paid_launch
    (D : OddLaunchDraw S o raw dOwner fOwner z) (P : PaidLaunch S D.layout)
    (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw)
    (s : EScale b (U.middle b) (U.pending b) (unpaidLong P.done fOwner).length m (unpaidSeven P.done).length)
    {ξ ξD ξ₁ uₑ u𝒻 cₑ : Rat} {kₑ : Nat} {isJ2 : Fin m→Bool}
    (A : AfterCRates U s z ξ ξD ξ₁ kₑ uₑ u𝒻)
    (large : U.threshold≤b) (bn : 1≤b) (start : BudgetB I) (guests : m≤2*hostOrder b)
    (base : LaunchReads I o raw fOwner isJ2 kₑ ξ s.initial uₑ u𝒻 cₑ s.Q.Y s.Q.Z s.scatter)
    (baseD : RawDTests (oddPalette o) o I.residual (fun i=>raw (dOwner i))
      (originalDPins R.launch) (U.pending b) A.F s.initial ξD A.center)
    (dLengths : ∀ i a,lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11)
    (special : ∀ a,startAt I a=o∨stopAt I a=o→a∈S.before)
    (rawLong : ∀ x≠o, Near (endIncidence x (allLongPairs R.launch):Rat) (2*s.long) ξ₁)
    (oldCap : ∀ x≠o,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_C_launch D P R s A large bn start guests base baseD dLengths special rawLong oldCap
  exact paid.finish

end BHPT.PathCase.StageG.CPanel
