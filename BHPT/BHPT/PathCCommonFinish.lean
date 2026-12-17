module
public import BHPT.PathCLaunchFinish

@[expose] public section

/-! The post-B proof calls the actual C draw, actual matched payment,
and the D/E/F/G packing. This interface takes an odd-payment history
from B and exposes the remaining setup as explicit original tests
and scalar prices. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge ConditionalBanks
variable {c d k b m : Nat} {U : Orders c d k}
variable {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

structure BeforeLaunch (U : Orders c d k) (S : Sweep I) (o : V)
    (raw : Fin m→V→Bool) (dOwner : Fin (U.middle b)→Fin m) (fOwner : Fin (U.long b)→Fin m) : Prop where
  start : BudgetB I
  guests : m≤2*hostOrder b
  shCard : U.middle b≤m
  large : U.threshold≤b
  bn : 1≤b
  closed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false
  special : ∀ a,startAt I a=o∨stopAt I a=o→a∈S.before
  odd : ∀ e∈I.residual.edges,e.low=o∨e.high=o→e∈S.edges
  old : ∀ i,column (S.before.map Sigma.fst) i≤1
  cap : ∀ x≠o,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b)
  origLen : ∀ a : CropAddress C,lengthAt a≤11
  total : S.before.length≤hostOrder b
  dInj : ∀ {i a},dOwner i=dOwner a→i=a
  fInj : ∀ {i a},fOwner i=fOwner a→i=a
  apart : ∀ i a,dOwner i≠fOwner a
  dLengths : ∀ i a,lengthAt (⟨dOwner i,a⟩ : CropAddress C)=11
  fLengths : ∀ i a,lengthAt (⟨fOwner i,a⟩ : CropAddress C)=11
  cover : ∀ a : CropAddress C,lengthAt a=7 ∨
    (lengthAt a=11 ∧ ((∃ i,dOwner i=a.1) ∨ (∃ i,fOwner i=a.1)))
  dSize : ∀ i,(C (dOwner i)).count=U.pending b+1
  dOnce : ∀ i,column (S.before.map Sigma.fst) (dOwner i)=1
  fSize : ∀ i,(C (fOwner i)).count=U.long b
  f2 : 2≤U.long b

structure CommonLaunchUse (U : Orders c d k) (I : Exterior C b) (o : V)
    (raw : Fin m→V→Bool) (dOwner : Fin (U.middle b)→Fin m)
    (fOwner : Fin (U.long b)→Fin m) (z : Rat) (J : LaunchDeck L T (U.middle b) (U.pending b) (U.long b) n t)
    (rawSame : J.raw=raw) where
  scale : EScale b (U.middle b) (U.pending b) n m t
  ξ : Rat
  ξD : Rat
  ξ₁ : Rat
  uₑ : Rat
  u𝒻 : Rat
  cₑ : Rat
  kₑ : Nat
  isJ2 : Fin m→Bool
  rates : AfterCRates U scale z ξ ξD ξ₁ kₑ uₑ u𝒻
  base : LaunchReads I o raw fOwner isJ2 kₑ ξ scale.initial uₑ u𝒻 cₑ scale.Q.Y scale.Q.Z scale.scatter
  baseD : RawDTests (oddPalette o) o I.residual (fun i=>raw (dOwner i))
    (originalDPins J) (U.pending b) rates.F scale.initial ξD rates.center
  rawLong : ∀ x≠o,Near (endIncidence x (allLongPairs J):Rat) (2*scale.long) ξ₁

variable {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)}
  {dOwner : Fin (U.middle b)→Fin m} {fOwner : Fin (U.long b)→Fin m}
  {z : Rat}

theorem paid_from_B_odd_receipt (B0 : BeforeLaunch U S o raw dOwner fOwner)
    (K Q : Nat) (Klo : 41≤K)
    (pairCap : ∀ x y,x≠o→y≠o→y≠x→
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤Q)
    (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat)≤1/2)
    (variance : let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2)
    (fallback : CropAddress C) (J2 : List (Fin m)) (nd : J2.Nodup)
    {k₀ : Nat}
    (stock : ∀ x y,x≠y→x≠o→y≠o→
      5*oddRadius (hostOrder b)+1≤(J2.filter (fun a=>raw a x && raw a y)).length)
    (supply : ∀ i∈J2,k₀+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<k₀)
    (room : ∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length)
    {dRate ξ F : Rat} (ξ0 : 0≤ξ) (density : 0≤dRate ∧ dRate≤1)
    (dRows : ∀ i,Marginal (oddPalette o) o I.residual dRate ξ (raw (dOwner i)) F)
    (dSupply : ((U.pending b):Rat)+radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) ξ z≤F*F*(b:Rat))
    (price : ∀ (D : OddLaunchDraw S o raw dOwner fOwner z) (P : PaidLaunch S D.layout)
      (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw),
      Nonempty (CommonLaunchUse U I o raw dOwner fOwner z R.launch rfl)) :
    Nonempty (PaidCrops I) := by
  obtain ⟨D⟩ := draw_for_launch S o raw dOwner fOwner K Q B0.bn B0.special
    (launch_board_count S o raw dOwner B0.bn B0.guests B0.shCard Klo)
    pairCap z z0 jump variance
  obtain ⟨P⟩ := pay_after_common_draw D B0.closed B0.special B0.odd fallback J2 nd
    B0.old B0.cap B0.origLen B0.total stock supply wide room
  have R := actual_routes D P.before P.onlySeven B0.special B0.closed @B0.dInj @B0.fInj
    B0.apart B0.dLengths B0.fLengths B0.cover B0.dSize B0.dOnce B0.fSize B0.f2
    (fun i=>B0.old _) P.caps B0.bn ξ0 density dRows dSupply
  obtain ⟨E⟩ := price D P R
  exact paid_from_C_launch D P R E.scale E.rates B0.large B0.bn B0.start B0.guests
    E.base E.baseD B0.dLengths B0.special E.rawLong B0.cap

theorem pack_from_B_odd_receipt (B0 : BeforeLaunch U S o raw dOwner fOwner)
    (K Q : Nat) (Klo : 41≤K)
    (pairCap : ∀ x y,x≠o→y≠o→y≠x→
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤Q)
    (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat)≤1/2)
    (variance : let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2)
    (fallback : CropAddress C) (J2 : List (Fin m)) (nd : J2.Nodup)
    {k₀ : Nat}
    (stock : ∀ x y,x≠y→x≠o→y≠o→
      5*oddRadius (hostOrder b)+1≤(J2.filter (fun a=>raw a x && raw a y)).length)
    (supply : ∀ i∈J2,k₀+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<k₀)
    (room : ∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length)
    {dRate ξ F : Rat} (ξ0 : 0≤ξ) (density : 0≤dRate ∧ dRate≤1)
    (dRows : ∀ i,Marginal (oddPalette o) o I.residual dRate ξ (raw (dOwner i)) F)
    (dSupply : ((U.pending b):Rat)+radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) ξ z≤F*F*(b:Rat))
    (price : ∀ (D : OddLaunchDraw S o raw dOwner fOwner z) (P : PaidLaunch S D.layout)
      (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw),
      Nonempty (CommonLaunchUse U I o raw dOwner fOwner z R.launch rfl)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_B_odd_receipt B0 K Q Klo pairCap z0 jump variance fallback J2 nd stock supply wide room ξ0 density dRows dSupply price
  exact paid.finish

end BHPT.PathCase.StageG.CPanel
