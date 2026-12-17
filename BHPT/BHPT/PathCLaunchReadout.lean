module
public import BHPT.PathCLaunchPhysical

@[expose] public section

/-! Read the C launch from primitive, unlabelled B-state tests.
Permuted panel fields and actual short/long catalogues are never
separately assumed. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine ConditionalBanks CPrecharge
variable {b m j q g : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
variable {dOwner : Fin j→Fin m} {fOwner : Fin g→Fin m}
  {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)} {z : Rat}
local notation "V" => Fin (hostOrder b)

structure LaunchReads (I : Exterior C b) (o : V) (raw : Fin m→V→Bool)
    (fOwner : Fin g→Fin m) (isJ2 : Fin m→Bool) (k : Nat)
    (ξ d uₑ u𝒻 c targetY targetZ : Rat) (scatter : Nat) : Prop where
  graph : Marginal (oddPalette o) o I.residual d ξ full 1
  shortRow : ∀ i,isJ2 i=true → Marginal (oddPalette o) o I.residual d ξ (raw i) uₑ
  j2Size : ∀ i,(rawSeven I i).length=if isJ2 i then 2*k else 0
  j2Free : ∀ x y : V,x≠y→x≠o→y≠o→
    Near (((List.finRange m).countP (fun i=>(raw i x && raw i y) && isJ2 i)):Rat) targetY ξ
  j2Ends : ∀ x y : V,x≠y→x≠o→y≠o→
    Near (((List.finRange m).countP (fun i=>decide (x∈rawSeven I i) && raw i y)):Rat) targetZ ξ
  j2Adj : ∀ i x,isJ2 i=true → x≠o → raw i x=true →
    Near ((rawSeven I i).countP (AdjBit I.residual x):Rat) (d*((rawSeven I i).length:Rat)) ξ
  anchors : ∀ x,x≠o → Near (endIncidence x (allSevenPairs I):Rat) c ξ
  scatterCap : ∀ x y,x≠y → ((allSevenPairs I).countP (pairTest x y))≤scatter
  longRows : LongBase (oddPalette o) o I.residual (fun i=>raw (fOwner i)) u𝒻 d ξ

theorem launch_core_from_actual
    (D : OddLaunchDraw S o raw dOwner fOwner z) (P : PaidLaunch S D.layout)
    (R : SweepRoutes P.done D.layout dOwner fOwner q raw)
    (s : EScale b j q (unpaidLong P.done fOwner).length m (unpaidSeven P.done).length)
    {ξ uₑ u𝒻 c : Rat} {k : Nat} {isJ2 : Fin m→Bool}
    (bn : 1≤b) (ξ0 : 0≤ξ) (density : 0≤s.initial ∧ s.initial≤1)
    (base : LaunchReads I o raw fOwner isJ2 k ξ s.initial uₑ u𝒻 c s.Q.Y s.Q.Z s.scatter) :
    LaunchCore R.launch s (oddPalette o) (registeredRows S o raw dOwner)
      ξ z uₑ u𝒻 c k isJ2 :=
  ⟨P.live,oddPalette_len o,bn,ξ0,density,D.tests,List.mem_cons_self ..,base.graph,
    (fun i hi=>⟨raw_registered S o raw dOwner i,base.shortRow i hi⟩),base.j2Size,
    base.j2Free,base.j2Ends,base.j2Adj,base.anchors,base.scatterCap,base.longRows,
    (fun i=>raw_registered S o raw dOwner (fOwner i))⟩

theorem launch_angles_from_actual
    (D : OddLaunchDraw S o raw dOwner fOwner z) (P : PaidLaunch S D.layout)
    (R : SweepRoutes P.done D.layout dOwner fOwner q raw)
    (s : EScale b j q (unpaidLong P.done fOwner).length m (unpaidSeven P.done).length)
    (special : ∀ a,startAt I a=o∨stopAt I a=o→a∈S.before)
    {ξ : Rat} {r : Nat}
    (rawLong : ∀ x≠o,Near (endIncidence x (allLongPairs R.launch):Rat) (2*s.long) ξ)
    (hostCap : ∀ x≠o,column (visits (Work.entries S.bills)) x≤r)
    (starPrice : z+(ξ+(r:Rat))/2≤s.jerr)
    (diagPrice : (b:Rat)*(z+(ξ+(r:Rat))/2)≤s.ε) :
    LaunchAngles R.launch s :=
  launch_angles_from_mates o D.perm (D.order.length_eq.trans (oddPalette_len o))
    (D.order.nodup_iff.mpr (oddPalette_nd o))
    (fun h=>((oddPalette_mem o o).mp (D.order.mem_iff.mp h)) rfl)
    (fun x h=>D.order.mem_iff.mpr ((oddPalette_mem o x).mpr h))
    R.launch s P.before P.onlySeven special rawLong hostCap D.mates starPrice diagPrice

end BHPT.PathCase.StageG.CPanel
