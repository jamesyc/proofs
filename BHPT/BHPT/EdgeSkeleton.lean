module
public import BHPT.EdgeOldLedger

@[expose] public section

/-! The pin comparison leaves a deterministic skeleton receipt.
Its factor K was pre-paid by the original skeleton bills, so it
does not multiply the precision required of the degree datum. -/
namespace BHPT.AtomPrep.Decomp.Stage
open Coins Nibble PinMerge PinColor FamilyAnchorState AtomDecomposition
variable {g K v l w : Nat} {F : Family g} (S : Stage F K w l v)
    (X : S.uncut.Scaffold v) (hist : SkeletalHistory v g 1)
    (pos : 1≤l)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (cap : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)

include pos bills chron in
theorem skeleton_tariff (y : Fin v) :
    X.oldPaid (S.uncut.tariff []) [y]≤5*labelMultiplicity (hist.charge 0) y := by
  rw [←S.skeleton_degree_exact X hist bills chron y,←Nat.mul_assoc]
  unfold Scaffold.oldPaid
  have e := SmallCore.mass_scale S.uncut.nonhubSites (5*K) (fun s =>
    if X.label s.1 s.2∈[y] then sitePrice (nonhubDegrees S.uncut) s else 0)
  unfold SmallCore.mass at e
  rw [←e]
  apply DegreeLedger.sum_map_le
  intro q m
  have nh : q.2∉(S.uncut q.1).hubs := of_decide_eq_true
    (List.mem_filter.mp (S.uncut.nonhub_sites_mem.mp m)).2
  by_cases t : X.label q.1 q.2∈[y]
  · simp only [ite_eq_left t,sitePrice,tariff,nonhubDegrees,nonhubWeights,ite_eq_left nh,
      fixed_here (S.uncut_costed pos)]
    exact S.uncut.source_degree (S.uncut_costed pos) _ _
  simp [t]

def skeletonFee (v w : Nat) (a : Rat) : Rat := a/(v:Rat)*(10*(7/(w:Rat)*(v:Rat)+1))

include pos bills chron cap in
theorem skeleton_pair {b c : SourceFare F} {a : Rat} (f : Edge v) (v0 : 0<v)
    (bb : Scaffold.Under b (S.uncut.tariff []) a)
    (cc : Scaffold.Under c (S.uncut.tariff []) a) (a0 : 0≤a) :
    X.skelScore (Scaffold.tipPair f b c)≤skeletonFee v w a := by
  have one (y : Fin v) :
      (X.oldPaid (S.uncut.tariff []) [y]:Rat)≤5*(7/(w:Rat)*(v:Rat)+1) := by
    have h := Rat.natCast_le_natCast.mpr (S.skeleton_tariff X hist pos bills chron y)
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (cap y) (by decide))
  have hh := rat_add_le (one f.high) (one f.low)
  have bound := Rat.mul_le_mul_of_nonneg_left hh (ratio_nonneg a0 v0)
  unfold Scaffold.oldPaid at bound
  rw [cast_sum_nat,cast_sum_nat,List.map_map,List.map_map,
    ←rat_sum_map_add,←rat_sum_map_scale] at bound
  apply Rat.le_trans _ (Rat.le_trans bound (by unfold skeletonFee;grind))
  apply rat_sum_map_le
  intro q _
  simpa only [Function.comp_def,sitePrice,List.mem_singleton] using
    (Scaffold.tip_pair_cover f v0 bb cc q.1 q.2 (X.label q.1 q.2)).2

end BHPT.AtomPrep.Decomp.Stage
