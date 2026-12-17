module
public import BHPT.SmallCoreHeavyDelivery
public import BHPT.SmallCoreHeavyBlockInput
public import BHPT.SmallCoreHeavyPrepayBand
public import BHPT.SmallCoreHeavySampledReserve

@[expose] public section

/-! The concentrated branch with actual physical payment. One and the same
terminal core is used both for the exact payment and for the regular factor. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
open Internal SampleFactorial.Tickets
variable {n Q : Nat} {δ : Rat}

structure PaidHeavy (F : Family b) (δ : Rat) where
  state : State F
  core : FullCore state
  primary : NativePrimary core
  partition : (MultiLeaf.oldNames core.frames ++ primary.paid.map NativePrimary.paidName).Perm
    ((Edge.graphComplete b).edges.map Subtype.val)
  degree : (residualGraph core.frames (primary.paid.map Prod.fst)).DegreeBand
      (exactMean F) (δ*exactMean F)
  factor : (residualGraph core.frames (primary.paid.map Prod.fst)).Reserve (reserveSize (exactMean F))

namespace ConcentratedBlock
variable (D : ConcentratedBlock F n T R) (p : BlockParameters b n Q T R δ)

include D p in
theorem room :
    (b:Rat)+2*BlockClass.theta R*(n:Rat)≤(5:Rat)/100*exactMean F := by
  have mean := D.data.mean_lower (D.source p).b0
  have q := (D.source p).tiny_limit
  have x := Rat.mul_le_mul_of_nonneg_right q (Rat.natCast_nonneg (a:=n))
  have y := Rat.mul_le_mul_of_nonneg_right (ClassData.theta_le_rho p) (Rat.natCast_nonneg (a:=n))
  have z := p.short
  have a : 0≤(n:Rat) := Rat.natCast_nonneg
  grind

include D p in
theorem paid : Nonempty (PaidHeavy F δ) := by
  let A := D.source p
  let i : Fin b := ⟨0,A.b0⟩
  let small := Raw.guestMass F (BlockClass.theta R) n D.r D.data.count i <
    (70:Rat)/100*exactMean F
  have even : b=2*(b/2) := by have h : b=2*(n/(2*Q)) := p.shape;omega
  have rich : decide small=true→A.Enough := by
    intro condition
    exact D.data.sample_good_mass p D.fits D.cores i (of_decide_eq_true condition)
  obtain ⟨d⟩ := A.deliver even (decide small) rich
  have tr := d.plan.full_log d.front d.back
  have h := d.plan.full_core tr
  have paid := tr.paid_originals A.paid A.unique
  have direct := trace_directed tr A.directed
  have kept := tr.keeps_original
  have prior := D.data.prepayment_band p D.fits D.cores d.plan h tr d.back.caps d.spread
  have rel := ClassData.theta_le_rho p
  have n0 : 0<n := by have n4 := p.bounds.2.2.2.2; omega
  by_cases low : small
  · obtain ⟨B⟩ := Raw.native_pay_primary D.data.count D.fits h kept direct
      (precision R) rel D.data.concentrated p.short
    have δ0 : 0≤δ := by have a:=p.scale;have z:=A.p0;grind
    obtain ⟨band,factor⟩ := d.plan.sampled_factor h d.front d.back.trace.keeps_original
      (D.seed_primary_home p) B (d.expands (decide_eq_true low)) δ δ0 p.budget prior
    rw [←NativePrimary.paid_ids B] at band factor
    exact ⟨⟨_,h,B,NativePrimary.paid_exact_partition B paid.1 paid.2,band,Classical.choice factor⟩⟩
  · obtain ⟨B,partition,band,factor⟩ := Raw.native_pay_and_reserve D.data.count D.fits h kept
      paid.1 paid.2 direct (precision R) δ (BlockClass.theta_pos A.r0) rel n0
      (Rat.le_of_lt A.t0) i (D.data.maximum i) D.data.concentrated p.short
      (fun j => D.data.sameRank j i) (Rat.not_lt.mp low) (D.room p) prior
    exact ⟨⟨_,h,B,partition,band,Classical.choice factor⟩⟩
end ConcentratedBlock
end BHPT.SmallCore.Heavy
