module
public import BHPT.PathPCanonicalSpend
public import BHPT.PathCRosterEnvelope

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge PinMerge
variable {c d k b m : Nat} {U : Orders c d k} {Fam : Family m}
  {B : (i : Fin m)→BarePacking (Fam i)} {C : Plans B} {I : Exterior C b}
  {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)}
  {dOwner : Fin (U.middle b)→Fin m} {fOwner : Fin (U.long b)→Fin m} {z : Rat}

/-- The original endpoint rows, before the odd repair or the paired relabelling. -/
def preCArmPins (I : Exterior C b) (owner : Fin j→Fin m) (i : Fin j) :=
  ((realAddresses C).filter (fun a=>a.1==owner i)).flatMap (endsList I)

def preCLongPairs (I : Exterior C b) (owner : Fin g→Fin m) :=
  ((realAddresses C).filter (fun a=>(lengthAt a==11) && decide (∃ i,owner i=a.1))).map (endsAt I)

theorem priced_common_launch {C₀ j r : Nat} (G : U.P2Bounds b C₀ j)
    (A : StageBLaunch U I o raw dOwner fOwner)
    (H : OddHistory I o ((List.finRange (U.middle b)).map dOwner))
    (D : OddLaunchDraw H.sweep o raw dOwner fOwner z) (P : PaidLaunch H.sweep D.layout)
    (R : SweepRoutes P.done D.layout dOwner fOwner (U.pending b) raw)
    (tNom : ((realAddresses C).filter (fun a=>lengthAt a==7)).length=U.short b*U.rows b)
    (scatter0 : 1≤r) (limit : (r+1)*sampleScale (hostOrder b)≤hostOrder b ∧
      r*(hostOrder b).log2^3≤hostOrder b)
    {ξD ξL uF cE : Rat} {isJ2 : Fin m→Bool}
    (z0 : 0≤z) (zCap : z≤U.rawCTick*(hostOrder b:Rat))
    (Dcap : ξD≤U.rawCTick*(hostOrder b:Rat)) (Lcap : ξL≤4*U.rawCTick*(hostOrder b:Rat))
    (floor : U.freeFloor≤uF)
    (base : LaunchReads I o raw fOwner isJ2 (U.rows b) (40*U.rawCTick*(hostOrder b:Rat))
      (U.physicalDensity b) (U.sevenFree b) uF cE (U.canonicalGuest b).Y (U.canonicalGuest b).Z r)
    (baseD : RawDTests (oddPalette o) o I.residual (fun i=>raw (dOwner i))
      (preCArmPins I dOwner) (U.pending b) (U.armNominal G.order).prior (U.physicalDensity b)
      ξD (U.armNominal G.order).endCenter)
    (rawLong : ∀ x≠o,Near (endIncidence x (preCLongPairs I fOwner):Rat)
      (2*ratio (U.long b*U.long b) (hostOrder b)) ξL) :
    Nonempty (CommonLaunchUse U I o raw dOwner fOwner z R.launch rfl) := by
  let n := (unpaidLong P.done fOwner).length
  let t := (unpaidSeven P.done).length
  have off (a : CropAddress C) (ha : a∈P.extra) (i : Fin (U.long b)) : fOwner i≠a.1 := by
    intro eq
    have x := P.onlySeven a ha
    have y : lengthAt a=11 := by
      rcases a with ⟨a,q⟩
      change fOwner i=a at eq
      subst a
      exact A.fLengths i q
    omega
  have F := stageC_long_envelope P.before off A.fSize A.fLengths @A.fInj (fun i=>H.one _)
  have T := seven_envelope P.caps tNom
  have B := actual_seven_lower U G.order P.caps tNom G.eHost.tilts
  let N := hostOrder b
  let w := U.v*U.v
  have hw : 0<16*w := Nat.mul_pos (by decide) (Nat.mul_pos U.positive.2.1 U.positive.2.1)
  have rr : 32*w≤N := G.eHost.tilts
  have nn : 0<N := Nat.succ_pos _
  have zz : N≤t := by
    have f : (16*w)*N≤N^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right N (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans f B) hw
  have bb : 40≤N := by
    have v := U.constants
    have m := U.monotone.1
    have z := Nat.le_mul_of_pos_left U.v U.positive.2.1
    omega
  have sizes : 40≤t ∧ N≤t ∧ n≤U.long b*U.long b ∧ t≤U.short b*U.rows b ∧
      U.short b*U.rows b≤t+2*N ∧ m≤2*N := ⟨Nat.le_trans bb zz,zz,F.1,T.1,T.2,A.guests⟩
  obtain ⟨rates,f,g⟩ := U.p2_afterC_rates G sizes scatter0 limit z0 zCap Dcap Lcap floor
  have DD : RawDTests (oddPalette o) o I.residual (fun i=>raw (dOwner i))
      (originalDPins R.launch) (U.pending b) rates.F (U.physicalDensity b) ξD rates.center := by
    rw [f,g]
    exact baseD
  refine ⟨⟨U.p2EScale G.order r,40*U.rawCTick*(hostOrder b:Rat),ξD,ξL,
    U.sevenFree b,uF,cE,U.rows b,isJ2,rates,base,DD,?_⟩⟩
  exact rawLong

end BHPT.PathCase.StageG.CPanel
