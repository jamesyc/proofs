module
public import BHPT.SmallCoreNativeFinalReceipt
public import BHPT.AtomDecompNormalize

@[expose] public section

/-! The numerical and combinatorial rejoin of the two bin regimes.
This is a reduction, not a claim that the special-guest schedules
specified by the two remaining hypotheses have been constructed. -/
namespace BHPT.SmallCore.Regular

namespace Layout
open SafePairs SafePairs.Native SlotJoin Paper
variable {F : Family g} {n spare I T e : Nat} (U : RawLedger F n spare (n/(2*I)) T (gap e))
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G (sort_family U.regular) D n R δ β p qual)
  (r : RosterSource (sort_family U.regular) G)

/-- What the early and late special-guest constructions still have to
produce.  Choice of the affine kernel, physical ordinary slots and actual
low placements are *internal* to the reduction. -/
structure FringeConstruction where
  prior : List (Edge (m+1+p))
  pool : Graph (m+1+p)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits prior
  available : pool.edges⊆(debitForest Z.hostGraph (Z.internalDebits++prior)).edges
  ends : ∀ d∈pool.edges,d.low∈Z.exceptionalLabels ∧ d.high∈Z.exceptionalLabels
  rows : PassiveRows pool (passive (totalEdges U.ordinary) n)
  finish : ∀ {lo : ∀ x,0≤Z.terminalBase x} {hi : ∀ x,Z.terminalBase x≤1}
    (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
    (B : PhysicalOrdinaryInput U pool)
    (A : Z.NativeLowPhases C B (lowTh R n) (lowTh R n) (lowTh R n) prior Z.exceptionalLabels),
    Nonempty (A.LateReceipt r)

def combinedLowCap (R n : Nat) := (lowTh R n+lowTh R n)+(lowTh R n+lowTh R n)

set_option maxHeartbeats 1200000 in
theorem pack_fringe_construction {ν : Rat} (L : Z.FringeConstruction U r)
    (input : SortedInput (sort_family U.regular) n m)
    (registered : U.giantNames⊆D)
    (scale : Scale n R δ) (accepted : Accepted G n R (kept (sort_family U.regular) m D))
    (profile : Z.TerminalCoarse ν (combinedLowCap R n))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    (I0 : 0<I) (ss : 100*spare≤n) (bigR : 100000≤R)
    (betaLo : farRate≤β) (betaHi : β≤1/3000)
    (density : lowDensity R I≤e) (order : lowOrder R I≤n) :
    Nonempty (Packing n F) := by
  obtain ⟨lo,hi⟩ := Z.terminal_kernel_unit (Z.coarse_numerics ν _ profile scale accepted)
  obtain ⟨C⟩ := (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).choose
  obtain ⟨B⟩ := PhysicalOrdinaryInput.make U L.rows I0 (LowCuts.eSlot density) (LowCuts.nSlot order)
  obtain ⟨A⟩ := native_low_compatible C B input registered L.run L.available L.ends
    I0 ss bigR profile.size betaLo betaHi density order
  obtain ⟨late⟩ := L.finish C B A
  exact A.packing_of_receipt r late profile scale accepted thin cheap profile.size

end Layout

theorem Near.base_accepted {F : Family g} {D : List (Fin g)} {n m R κ p T : Nat} {δ β : Rat}
    (A : Near F D n m R κ δ β p) (s : SortedInput F n m)
    (cap : ∀ i,i∉D→(F i).coreExcess≤T) (stock : 4*T+1≤coreBudget n R)
    (k0 : 10≤κ) : Accepted (primary F A.origins) n R (kept F m (flagged F n A.origins D)) := by
  constructor
  · intro y _
    apply half
    have lo := A.large y
    change n≤2*sizes F (A.origins.first y)
    apply Nat.le_of_not_gt
    intro bad
    have a := Nat.mul_le_mul_left κ (show 2*sizes F (A.origins.first y)≤n by omega)
    rw [Nat.mul_left_comm] at a
    have b := Nat.mul_le_mul_right n k0
    omega
  · intro y _
    exact Nat.le_trans (s.bounded (A.origins.first y)) (by omega)
  · intro y h
    have notin : A.origins.first y∉D :=
      fun he => (kept_iff F m _ y).mp h _ (A.origins.in_bin y) (List.mem_append_left _ he)
    have actual := cap (A.origins.first y) notin
    unfold Tree.coreExcess at actual
    change (F (A.origins.first y)).coreCount≤_
    omega

namespace Paper

def jointDensity (e₀ : Nat) := max e₀ (max (10^210) (lowDensity R (intensity R)))
def jointOrder (n₀ : Nat) := max n₀ (max (threshold R) (max terminalCutoff (lowOrder R (intensity R))))
def coreFactor (e₀ : Nat) := jointDensity e₀*(2*intensity R)
def reserve (n : Nat) := n/10000

theorem joint_density_ok (e₀ : Nat) : gap (jointDensity e₀)≤allowance ∧
    lowDensity R (intensity R)≤jointDensity e₀ := by
  exact ⟨inverse_gap_decreases (by decide +kernel)
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)),
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩

theorem intensity_pos_of {R : Nat} (r : 0<R) : 0<intensity R := by
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos r))
    (BlockClass.blockQ_pos r))

theorem intensity_positive : 0<intensity R := intensity_pos_of (by decide +kernel)
theorem coreFactor_pos (e₀ : Nat) : 0<coreFactor e₀ := by
  unfold coreFactor
  exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0<1000000) (LowCuts.eSmall (joint_density_ok e₀).2))
    (Nat.mul_pos (by decide : 0<2) intensity_positive)
theorem joint_order_ok (n₀ : Nat) {n : Nat} (order : jointOrder n₀≤n) :
    threshold R≤n ∧ terminalCutoff≤n ∧ lowOrder R (intensity R)≤n := by
  have a := Nat.le_trans (Nat.le_max_right ..) order
  have b := Nat.le_trans (Nat.le_max_right ..) a
  exact ⟨Nat.le_trans (Nat.le_max_left ..) a,Nat.le_trans (Nat.le_max_left ..) b,
    Nat.le_trans (Nat.le_max_right ..) b⟩

abbrev NormalLedger (F : Family g) (n e₀ : Nat) :=
  RawLedger F n (reserve n) (n/(2*intensity R)) (n/intensity R) (gap (jointDensity e₀))

abbrev binTop {F : Family g} {n e₀ : Nat} (U : NormalLedger F n e₀) :=
  lastBin (totalEdges U.ordinary) n
abbrev passiveCount {F : Family g} {n e₀ : Nat} (U : NormalLedger F n e₀) :=
  passive (totalEdges U.ordinary) n

abbrev FarLayout {F : Family g} {n e₀ : Nat} (U : NormalLedger F n e₀) :=
  Far (sort_family U.regular) U.giantNames n (binTop U) R δ farRate terminalFar (passiveCount U)
abbrev NearLayout {F : Family g} {n e₀ : Nat} (U : NormalLedger F n e₀) :=
  Near (sort_family U.regular) U.giantNames n (binTop U) R κ δ nearRate (passiveCount U)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem core_reduction (n e₀ n₀ : Nat) (large : jointOrder n₀≤n)
    (far : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (_light : ∀ x,κ*load (sort_family U.regular) (binTop U) x+n≤2*(κ*n))
      (A : FarLayout U),Nonempty (A.plan.FringeConstruction U (RosterSource.far A.joined)))
    (near : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (A : NearLayout U),Nonempty (A.plan.FringeConstruction U (RosterSource.near A.origins))) :
    NormalCoreBranch (coreFactor e₀) n := by
  obtain ⟨ok,density⟩ := joint_density_ok e₀
  obtain ⟨order,terminal,low⟩ := joint_order_ok n₀ large
  have R0 : 0<R := by decide +kernel
  have big : 100000≤R := by decide +kernel
  have epos := Nat.lt_of_lt_of_le (show 0<1000000 by decide) (LowCuts.eSmall density)
  have ss : 100*reserve n≤n := by unfold reserve; omega
  have sep : 2*reserve n≤n := by omega
  have r := rates ok
  have scale := r.setup (Nat.le_trans (Nat.le_max_left ..) order)
  have stock := bounded_core R0 (Nat.le_trans (Nat.le_max_right ..) order)
  have charge := native_low_cap R0 (LowCuts.nCut low)
  intro g F normal budget
  obtain ⟨U,⟨selection⟩⟩ := aggregate_dispatch F n (reserve n) (jointDensity e₀) R κ r
    normal.fits order epos sep budget
  obtain ⟨host,sorted⟩ := U.ledger.input r (Nat.le_trans (Nat.le_max_left ..) order)
  have cap := U.ledger.original_ids.2
  cases selection with
  | far light A =>
    obtain ⟨L⟩ := far U light A
    have profile := terminal_far_numeric_profile A sorted scale terminal host
      (fun x => far_ceiling (by decide +kernel : 0<κ) _ (light x)) _ charge
    exact A.plan.pack_fringe_construction U _ L sorted (fun _ h => h) scale
      (A.joined.accepted sorted _ cap stock) profile r.thin (by decide +kernel)
      intensity_positive ss big (Rat.le_refl) (by decide +kernel) density low
  | near _ A =>
    obtain ⟨L⟩ := near U A
    have profile := terminal_near_numeric_profile A sorted scale terminal host _ charge
    exact A.plan.pack_fringe_construction U _ L sorted (fun _ h => List.mem_append_left _ h) scale
      (A.base_accepted sorted cap stock r.k0) profile (Rat.le_trans r.thin r.order) (by decide +kernel)
      intensity_positive ss big r.order (by decide +kernel) density low

end Paper
end BHPT.SmallCore.Regular
