module
public import BHPT.SmallCoreNativeSpecialEnd

@[expose] public section

/-! Reduction to the original special-guest schedule. Apart from its
pre-payments and own leaves, no placement obligation on special
edges, donor panels, regular panels or low forests is assumed. -/
namespace BHPT.SmallCore.Regular
namespace Layout
open SafePairs SafePairs.Native SlotJoin Paper Assisted
variable {F : Family g} {n spare I T e : Nat} (U : RawLedger F n spare (n/(2*I)) T (gap e))
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G (sort_family U.regular) D n R δ β p qual)
  (r : RosterSource (sort_family U.regular) G)

/-- The named prepayment phase and exact remaining panel. All of
the late special work is done on the same historic placements. -/
structure SpecialConstruction (d : Nat) where
  prior : List (Edge (m+1+p))
  pool : Graph (m+1+p)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits prior
  panel : ∀ f,f∈(debitForest (cliqueZone Z.exceptionAndPassive) prior).edges ↔ f∈pool.edges
  rows : PassiveRows pool (passive (totalEdges U.ordinary) n)
  finish : ∀ {lo : ∀ x,0≤Z.terminalBase x} {hi : ∀ x,Z.terminalBase x≤1}
    (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
    (B : PhysicalOrdinaryInput U pool)
    (A : Z.NativeLowPhases C B (lowTh R n) (lowTh R n) (lowTh R n) prior Z.exceptionalLabels),
    Nonempty (A.SpecialReceipt r d)

variable {U Z r} {d : Nat} (J : Z.SpecialConstruction U r d)

theorem SpecialConstruction.endpoints (f : Edge (m+1+p)) (fm : f∈J.pool.edges) :
    f.low∈Z.exceptionalLabels ∧ f.high∈Z.exceptionalLabels := by
  have both := clique_iff_onPanel.mp (mem_debitForest.mp ((J.panel f).mpr fm)).1
  exact both

theorem SpecialConstruction.available :
    J.pool.edges⊆(debitForest Z.hostGraph (Z.internalDebits++J.prior)).edges := by
  intro f fm
  obtain ⟨_,out⟩ := mem_debitForest.mp ((J.panel f).mpr fm)
  refine mem_debitForest.mpr ⟨Edge.mem_complete _,fun h => ?_⟩
  have internal := (List.mem_append.mp h).resolve_right out
  have nm : Orientation.name (f.low,f.high)=f.val := by
    rw [Orientation.name,ite_eq_left (show f.low.val≤f.high.val from Nat.le_of_lt f.property)]
    rfl
  exact Z.exceptional_no_internal (J.endpoints f fm).2
    (Z.hit_internal_name (List.mem_map.mpr ⟨f,internal,nm.symm⟩))

def SpecialConstruction.toFringe (reserve : spare=n/10000) (large : 1000000≤d)
    (q : Scale n R δ) (a : Accepted G n R (kept (sort_family U.regular) m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    (host : m+1+p=2*n+1) (scale : Z.DonorScale d) (order : lowOrder R I≤n) :
    Z.FringeConstruction U r where
  prior := J.prior
  pool := J.pool
  run := J.run
  available := J.available
  ends := J.endpoints
  rows := J.rows
  finish := by
    intro lo hi C B A
    obtain ⟨W⟩ := J.finish C B A
    have pos : 1≤lowTh R n :=
      Nat.div_pos (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (LowCuts.nCut order))
        (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (den_min q.Rpos))
    exact W.finish J.run (fun _ h => h) pos (LowCuts.nSmall order) reserve large q a thin cheap host scale J.panel

end Layout

namespace Paper

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem core_of_special (n e₀ n₀ : Nat) (large : jointOrder n₀≤n)
    (far : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (_light : ∀ x,κ*load (sort_family U.regular) (binTop U) x+n≤2*(κ*n))
      (A : FarLayout U),Nonempty (A.plan.SpecialConstruction U (RosterSource.far A.joined) farHeight))
    (near : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (A : NearLayout U),Nonempty (A.plan.SpecialConstruction U (RosterSource.near A.origins) nearHeight)) :
    NormalCoreBranch (coreFactor e₀) n := by
  have r := rates (joint_density_ok e₀).1
  obtain ⟨order,_,low⟩ := joint_order_ok n₀ large
  have size := Nat.le_trans (Nat.le_max_left ..) order
  have q := r.setup size
  have stock := bounded_core q.Rpos (Nat.le_trans (Nat.le_max_right ..) order)
  apply core_reduction n e₀ n₀ large
  · intro g F U light A
    obtain ⟨J⟩ := far U light A
    obtain ⟨host,sorted⟩ := U.ledger.input r size
    have a := A.joined.accepted sorted U.giantNames U.ledger.original_ids.2 stock
    exact ⟨J.toFringe rfl (by decide +kernel) q a r.thin (by decide +kernel) host (far_scale A) low⟩
  · intro g F U A
    obtain ⟨J⟩ := near U A
    obtain ⟨host,sorted⟩ := U.ledger.input r size
    have a := A.base_accepted sorted U.ledger.original_ids.2 stock r.k0
    exact ⟨J.toFringe rfl (by decide +kernel) q a (Rat.le_trans r.thin r.order)
      (by decide +kernel) host (near_scale A sorted) low⟩

end Paper
end BHPT.SmallCore.Regular
