module
public import BHPT.SmallCoreHeavyRawInitial
public import BHPT.SmallCoreDiffuseBlockLemma

@[expose] public section

/-! VL §1.2, concentrated blocks. The unplaced order and all four
physical charges below are computed from the same original sites.
In particular both sample and later placements debit the degree and
child ledgers; no estimates are reset at the handover. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat}
open DiffuseOwner.SampleSchedule.Plan

structure Source (F : Family b) (T R : Nat) where
  seed : State F
  fixed : seed.LiveCore
  charged : seed.Charged
  paid : seed.Reserved
  unique : seed.DistinctOriginal
  directed : seed.Nonreciprocal
  homes : ∀ i,∃ x,x∈seed.live i
  roles : ∀ i,(seed.live i).length≤2*R^2
  users : ∀ x,(seed.usersOf x).length≤2*R^2
  t0 : 0<exactMean F
  big : 1000000≤R
  small : precision R≤sampleAlpha/1000000
  T0 : 0<T
  wide : 6000≤b
  micro : 1000*R^100*T≤b
  size : ∀ i,2≤(F i).size
  upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F
  cores : ∀ i,(F i).coreCount≤T
  light : ∀ i u,u∈(F i).coreLabels→u∉seed.live i→
    (tipCount (F i) u:Rat)≤2*precision R*exactMean F

namespace Source
variable (A : Source F T R)
include A

noncomputable def root (i : Fin b) := Classical.choose (A.homes i)

noncomputable def unplaced (i : Fin b) := order (F i) (A.root i) (A.seed.live i)

noncomputable def ok (i : Fin b) := good (F i) (A.root i) (A.seed.live i)
  (exactMean F/(T:Rat)) ((R:Rat)^4)

noncomputable def later (i : Fin b) (u : Fin (F i).order) : Nat :=
  mass (children (F i) (A.root i) (A.seed.live i) u) (tipCount (F i))

theorem later_cast (i : Fin b) (u : Fin (F i).order) :
    (A.later i u:Rat)=futureWeight (F i) (A.root i) (A.seed.live i) u := by
  unfold later futureWeight
  rw [rowMass_nat]

theorem off (i : Fin b) (u : Fin (F i).order) (h : u∈A.unplaced i) :
    u∈(F i).coreLabels ∧ u∉A.seed.live i :=
  (order_iff _ _ _ _).mp h

theorem p0 : 0<precision R := precision_pos A.big
theorem r0 : 0<R := by have h:=A.big;omega
theorem b0 : 0<b := by have h:=A.wide;omega

theorem small_site (i : Fin b) (u : Fin (F i).order) (h : u∈A.unplaced i) :
    (tipCount (F i) u:Rat)≤2*precision R*exactMean F :=
  A.light i u (A.off i u h).1 (A.off i u h).2

theorem edges (i : Fin b) : (F i).coreGraph.edges.length≤T := by
  have c := (F i).core_edge_count (A.fixed i _ (Classical.choose_spec (A.homes i)))
  have h := A.cores i
  omega

theorem degree_bound (i : Fin b) (u : Fin (F i).order) :
    (F i).coreGraph.degree u≤T :=
  Nat.le_trans (List.length_filter_le _ _) (A.edges i)

/-- A singleton core is already seeded. Every other occupied role can
therefore be charged to a positive original degree. -/
theorem positive_degree (i : Fin b) (u : Fin (F i).order)
    (core : u∈(F i).coreLabels) (free : u∉A.seed.live i) : 0<(F i).coreGraph.degree u := by
  obtain ⟨v,vm⟩ := A.homes i
  obtain ⟨p⟩ := (F i).core_connected core (A.fixed _ _ vm)
  cases path : p.tail with
  | nil =>
    have e : u=v := by simpa [path] using p.endpoint
    exact False.elim (free (e.symm ▸ vm))
  | cons z zs =>
    have walk := p.isWalk
    rw [path] at walk
    exact (F i).coreGraph.degree_pos_of_adj walk.1

theorem guest_tips (i : Fin b) :
    (mass (F i).coreLabels (tipCount (F i)):Rat)≤(101:Rat)/100*exactMean F := by
  have h := tip_partition (F i) (A.size i)
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (by omega :
    mass (F i).coreLabels (tipCount (F i))≤(F i).size)) (A.upper i)

theorem later_total (i : Fin b) (L : List (Fin (F i).order)) (nd : L.Nodup) :
    rowMass L (fun u => (A.later i u:Rat))≤(101:Rat)/100*exactMean F := by
  simp only [A.later_cast]
  exact Rat.le_trans (future_weight_total _ _ _ _ nd) (A.guest_tips i)

theorem later_bound (i : Fin b) (u : Fin (F i).order) :
    (A.later i u:Rat)≤(101:Rat)/100*exactMean F := by
  simpa [rowMass,Rat.add_zero] using A.later_total i [u] (by simp)

theorem bad_bound (i : Fin b) :
    rowMass ((A.unplaced i).filter fun u => !A.ok i u) (fun u => (tipCount (F i) u:Rat))≤
      4*exactMean F/(R:Rat)^4 := by
  have c0 : 0<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr A.r0)
  have tk : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr A.T0
  have dt : 0≤exactMean F/(T:Rat) := Rat.mul_nonneg (Rat.le_of_lt A.t0)
    (Rat.le_of_lt (Rat.inv_pos.mpr tk))
  have dc := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (A.edges i)) dt
  rw [Rat.div_mul_cancel (Rat.ne_of_gt tk)] at dc
  have h := bad_weight_charge (F i) (A.root i) (A.seed.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) dt
  have tw := A.guest_tips i
  apply Rat.le_of_mul_le_mul_right _ c0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt c0)]
  unfold unplaced ok
  unfold bad at h
  grind

noncomputable def layout : SampleFactorial.PoolLayout b 1 :=
  ⟨fun _ => 0, fun _ => sampleDenom 1 b,fun _ => sample_denom_positive 1 (by decide) b A.b0,
    fun _ _ => true⟩

def start : Ledger F 4 := ⟨A.seed,fun _ _ => 0⟩

noncomputable def goodTips (i : Fin b) (u : Fin (F i).order) : Nat :=
  if A.ok i u then tipCount (F i) u else 0

noncomputable def read (i : Fin b) (u : Fin (F i).order) : SampleFactorial.Site b 1 :=
  let m := min 1 ((A.goodTips i u:Rat)/(2*precision R*exactMean F))
  ⟨i,0,m,by
    have pos : 0<2*precision R*exactMean F := Rat.mul_pos (Rat.mul_pos (by decide) A.p0) A.t0
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a:=A.goodTips i u)) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    unfold m
    rw [Rat.min_def]
    split <;> first | decide | exact z,
    by unfold m;rw [Rat.min_def];split <;> grind⟩

noncomputable def task (sample : Bool) (i : Fin b) (u : Fin (F i).order) : Task F 1 4 :=
  let t := exactMean F
  let w := tipCount (F i) u
  let d := (F i).coreGraph.degree u
  ⟨A.read i u,u,
    fun j => if j=0 then d else if j=1 then A.later i u else if j=2 then
      (if A.ok i u then 0 else w) else A.goodTips i u,
    if A.ok i u then (if sample then [3] else []) else [0,1,2],
    fun j => if j=0 then 10000000*T else if j=1 then floorCap (10000000*t)
      else if j=2 then floorCap (10000000*t/(R:Rat)^4) else floorCap (t/100)⟩

theorem read_exact (i : Fin b) (u : Fin (F i).order) (m : u∈A.unplaced i) :
    (A.read i u).weight=(A.goodTips i u:Rat)/(2*precision R*exactMean F) := by
  let w := 2*precision R*exactMean F
  have pos : 0<w := Rat.mul_pos (Rat.mul_pos (by decide) A.p0) A.t0
  have hi : (A.goodTips i u:Rat)≤w := by
    unfold goodTips
    split
    · exact A.small_site i u m
    · exact Rat.le_of_lt pos
  have ub : (A.goodTips i u:Rat)/w≤1 := by
    apply div_le_from_mul pos
    rw [Rat.one_mul]
    exact hi
  change min 1 ((A.goodTips i u:Rat)/w)=_
  rw [Rat.min_def]
  split <;> grind

end Source
end BHPT.SmallCore.Heavy
