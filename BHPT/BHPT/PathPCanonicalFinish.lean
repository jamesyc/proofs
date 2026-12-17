module
public import BHPT.PathPCanonicalUse
public import BHPT.PathPScalarLiteral
public import BHPT.PathCGuardFromClock

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge PinMerge TerminalMoments
variable {c d k b m : Nat} {U : Orders c d k} {Fam : Family m}
  {B : (i : Fin m)→BarePacking (Fam i)} {C : Plans B} {I : Exterior C b}
  {raw : Fin m→Fin (hostOrder b)→Bool} {o : Fin (hostOrder b)}
  {dOwner : Fin (U.middle b)→Fin m} {fOwner : Fin (U.long b)→Fin m}
local notation "N" => (hostOrder b)
local notation "V" => Fin (hostOrder b)

theorem paid_from_literal_B (big : U.p2LiteralCutoff≤b)
    (A : StageBLaunch U I o raw dOwner fOwner)
    (tNom : ((realAddresses C).filter (fun a=>lengthAt a==7)).length=U.short b*U.rows b)
    {r : Nat} (r0 : 1≤r) (scatter : r≤fourthUp N+11)
    (pairs : ∀ x y,x≠o→y≠o→y≠x→
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤r)
    {ξD ξL uF cE : Rat} {isJ2 : Fin m→Bool}
    (supply : ∀ i,isJ2 i=true→(Sweep.originalSevens (C:=C) i).length=U.rows b)
    (Dcap : ξD≤U.rawCTick*(N:Rat)) (Lcap : ξL≤4*U.rawCTick*(N:Rat)) (floor : U.freeFloor≤uF)
    (base : LaunchReads I o raw fOwner isJ2 (U.rows b) (40*U.rawCTick*(N:Rat))
      (U.physicalDensity b) (U.sevenFree b) uF cE (U.canonicalGuest b).Y (U.canonicalGuest b).Z r)
    (baseD : RawDTests (oddPalette o) o I.residual (fun i=>raw (dOwner i))
      (preCArmPins I dOwner) (U.pending b) (U.armNominal A.large).prior (U.physicalDensity b)
      ξD (U.armNominal A.large).endCenter)
    (rawLong : ∀ x≠o,Near (endIncidence x (preCLongPairs I fOwner):Rat)
      (2*ratio (U.long b*U.long b) N) ξL) :
    Nonempty (PaidCrops I) := by
  obtain ⟨z0,zCap,draw,spread,G⟩ := U.p2_literal_window big r scatter
  let z := U.cLiteralError b
  let θ := U.rawCTick
  let ξ := 40*θ*(N:Rat)
  have θ0 := U.rawCTick_pos
  have ξ0 : 0≤ξ := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt θ0)) Rat.natCast_nonneg
  have h := G.raw
  have one : 1≤θ*(N:Rat) := by grind only
  have dt := U.cTick_members (x:=U.shortCoreFloor/46) (by simp [Orders.rawCRates])
  have reach : 46*θ≤U.shortCoreFloor := by
    have p := Rat.mul_le_mul_of_nonneg_right dt (by decide +kernel : (0:Rat)≤46)
    rw [Rat.div_mul_cancel (by decide : (46:Rat)≠0)] at p
    exact (Rat.mul_comm ..) ▸ p
  have wt := U.cTick_members (x:=U.ePoolInv⁻¹/104) (by simp [Orders.rawCRates])
  have width : 104*θ*U.ePoolInv≤1 := by
    have q := Rat.mul_le_mul_of_nonneg_right wt (by decide +kernel : (0:Rat)≤104)
    rw [Rat.div_mul_cancel (by decide : (104:Rat)≠0)] at q
    have m := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt U.ePoolInv_pos)
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt U.ePoolInv_pos)] at m
    rw [Rat.mul_comm 104 θ]
    exact m
  have three := c_guards_by_clock U G.order base G.root one Rat.le_refl reach width
  let J2 := (List.finRange m).filter isJ2
  have s : ∀ i∈J2,U.pending b+1≤(Sweep.originalSevens (C:=C) i).length := by
    intro i hi
    rw [supply i (List.mem_filter.mp hi).2,(U.row_sizes G.order).2.2.2.2.2]
    exact Nat.le_refl _
  have grow : ξD≤ξ := by grind only
  have dRows (i : Fin (U.middle b)) : Marginal (oddPalette o) o I.residual
      (U.physicalDensity b) ξ (raw (dOwner i)) (U.armNominal A.large).prior :=
    ⟨(baseD.guest i).unit,fun X nd len away=>((baseD.guest i).count X nd len away).grow grow⟩
  have p := U.path_density_unit G.order
  have W := U.p2_j2_wide G.order G
  exact paid_from_real_B (z:=z) A 41 r (by decide) pairs z0 draw.1 draw.2
    J2 three.1 three.2.1 s W.1 three.2.2 ξ0 ⟨Rat.le_of_lt p.1,p.2⟩ dRows
    (by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using U.p2_d_supply G zCap) (fun H D P R=>priced_common_launch G A H D P R tNom r0 spread
      (Rat.le_of_lt z0) zCap Dcap Lcap floor base baseD rawLong)

end BHPT.PathCase.StageG.CPanel
