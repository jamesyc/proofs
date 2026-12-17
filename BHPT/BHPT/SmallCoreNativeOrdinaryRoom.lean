module
public import BHPT.SmallCoreNativeSafeFloor
public import BHPT.SmallCoreOrdinaryNumericalGeometry

@[expose] public section

/-! Actual regular-host geometry at the ordinary stage: count the
complete native block roster, deduct only earlier safe-pair damage,
and leave uniform room for the later replay blacklists and debit. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev regLabels : List (Fin (m+1+p)) := Z.blockLabels (List.finRange Z.l)

theorem regular_cover_count : Z.regLabels.length+Z.fringeLabels.length=m+1+p := by
  have nd : (Z.regLabels++Z.fringeLabels).Nodup := by
    refine List.nodup_append.mpr ⟨Z.block_labels_nd (List.nodup_finRange _),Z.fringe_nodup,?_⟩
    intro a am b bm eq
    obtain ⟨j,_,u,uu⟩ := Z.block_labels_mem.mp am
    exact Z.reg_addr_fringe j u ((uu.trans eq).symm ▸ bm)
  have eq : (Z.regLabels++Z.fringeLabels).Perm (List.finRange (m+1+p)) :=
    (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr (by
      intro y
      constructor
      · intro _; exact List.mem_finRange _
      · intro _
        rcases Z.host_cover y with h|⟨j,u,eq⟩
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ (Z.block_labels_mem.mpr ⟨j,List.mem_finRange _,u,eq⟩))
  simpa only [List.length_append,List.length_finRange] using eq.length_eq

variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)

noncomputable def priorSafeDamage (earlier : List (Edge (m+1+p))) (nd : earlier.Nodup) :
    Graph (m+1+p) :=
  ⟨earlier.filter (fun e => decide (e∈(Z.safeHost (Z.selectedPair C)).edges)),nd.filter _⟩

noncomputable def safeAfter (earlier : List (Edge (m+1+p))) (nd : earlier.Nodup) :
    Graph (m+1+p) :=
  debitForest (Z.safeHost (Z.selectedPair C)) (Z.priorSafeDamage C earlier nd).edges

theorem safe_after_edges {earlier : List (Edge (m+1+p))} (nd : earlier.Nodup)
    (e : Edge (m+1+p)) :
    e∈(Z.safeAfter C earlier nd).edges ↔ e∈(Z.safeHost (Z.selectedPair C)).edges ∧ e∉earlier := by
  change _∈(debitForest _ _).edges ↔ _
  rw [mem_debitForest]
  simp only [priorSafeDamage,List.mem_filter,decide_eq_true_eq]
  grind

theorem safe_after_base {earlier : List (Edge (m+1+p))} (nd : earlier.Nodup)
    {x y : Fin (m+1+p)} (safe : (Z.safeAfter C earlier nd).Adj x y) :
    (Z.ordinaryBase (Edge.graphComplete _) earlier (Z.selectedPair C)).Adj x y := by
  obtain ⟨e,em,xy⟩ := safe
  obtain ⟨isSafe,unused⟩ := (Z.safe_after_edges C nd e).mp em
  change (OrdinaryPolicy.applyTo _ _ _).Adj _ _
  exact OrdinaryPolicy.preserves_safe ⟨e,isSafe,xy⟩
    ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete _,unused⟩,xy⟩

theorem safeAfter_neighborhood (earlier : List (Edge (m+1+p))) (nd : earlier.Nodup)
    (x : Fin (m+1+p)) :
    (forestNeighbors (Z.safeHost (Z.selectedPair C)) Z.regLabels x).length≤
      (forestNeighbors (Z.safeAfter C earlier nd) Z.regLabels x).length+
        (Z.priorSafeDamage C earlier nd).degree x := by
  classical
  let damage := Z.priorSafeDamage C earlier nd
  let lost := Z.regLabels.filter (fun y => decide (damage.Adj x y))
  have ndL := Z.block_labels_nd (List.nodup_finRange _)
  have lostN : lost.Nodup := ndL.filter _
  have lostB := adjacent_label_count damage x lost lostN (fun y m =>
    of_decide_eq_true (List.mem_filter.mp m).2)
  have rem := safeForest_neighbors (Z.safeHost (Z.selectedPair C)) (Z.safeAfter C earlier nd)
    Z.regLabels [] lost x ndL (by
      intro y ym yn yes
      apply Classical.byContradiction
      intro no
      have gone := (debit_missing_iff _ damage yes).mp no
      exact yn (List.mem_filter.mpr ⟨ym,decide_eq_true gone⟩))
  have identity : maskForest Z.regLabels []=Z.regLabels := by
    unfold maskForest
    exact List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [identity,List.length_nil,Nat.add_zero] at rem
  exact Nat.le_trans rem (Nat.add_le_add_left lostB _)

/-- Reserve a floor of n/50 choices, after deducting the actual
earlier safe-pair edge loss and all listed ordinary replay costs.
The price input is one additive actual ledger, not per-step success. -/
theorem ordinary_room_from_stock (earlier : List (Edge (m+1+p))) (nd : earlier.Nodup)
    (large : 100000≤Z.l) (host : m+1+p=2*n+1)
    (fringe : 100*Z.fringeLabels.length≤n)
    (theirSize other localLost contact initialLost : Nat)
    (treeRoom : theirSize≤n+1)
    (cost : other+localLost+contact+initialLost≤n/50)
    (preceding : ∀ i : Fin Z.l,∀ x : Fin (width n R),
      (Z.priorSafeDamage C earlier nd).degree ((Z.regLoc i).toFun x)≤initialLost) :
    (n/50+theirSize)+other+contact≤Z.regLabels.length ∧
    ∀ i : Fin Z.l,∀ x : Fin (width n R),
      (n/50+theirSize)+other+contact+localLost≤
        (forestNeighbors (Z.safeAfter C earlier nd) Z.regLabels ((Z.regLoc i).toFun x)).length := by
  have count := Z.regular_cover_count.trans host
  constructor
  · omega
  · intro i x
    have safe := Z.selected_safe_floor C large i x
    have stock := Z.block_labels_size (List.finRange Z.l)
    rw [List.length_finRange] at stock
    have localSize :
      (53*Z.l)*width n R=53*Z.regLabels.length := by rw [Nat.mul_assoc,stock]
    rw [localSize] at safe
    change 53*Z.regLabels.length≤100*(forestNeighbors (Z.safeHost (Z.selectedPair C)) Z.regLabels ((Z.regLoc i).toFun x)).length at safe
    have charges := Z.safeAfter_neighborhood C earlier nd ((Z.regLoc i).toFun x)
    have old := preceding i x
    omega

end BHPT.SmallCore.Regular.Layout
