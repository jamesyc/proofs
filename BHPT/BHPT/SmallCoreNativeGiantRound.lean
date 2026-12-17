module
public import BHPT.SmallCoreGiantSeedDebit

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family h} {n spare T₀ T : Nat} {ε : Rat} (U : RawLedger F n spare T₀ T ε)
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G (sort_family U.regular) D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable (cut threshold : Nat) (E : List (Edge (m+1+p))) (reserved : List (Fin (m+1+p)))

abbrev giantSeedDefault : Fin (m+1+p) := ⟨0,by omega⟩

/-- A single same-affine-choice state connecting actual §2-3 debits
to all genuine §4 placements and the still available ordinary seeds. -/
structure NativeGiantRound where
  high : HighPivotPlacement U.unrestricted cut U.unrestrictedPivot U.unrestrictedRoot
    Z.highDonor₀ Z.highDonor₁
  actualBin : high.bin=plantedPivotBin (m:=m) (p:=p) U
  pivot_in_fringe : ∀ i u,U.unrestrictedPivot i=some u→
    ∃ x∈excluded (sort_family U.regular) m D,high.bin i=activeHost p x
  settled : Z.GiantForestState C (seedLive U.unrestricted cut U.unrestrictedPivot)
    (lowGiantRoster (cut:=cut) U.unrestrictedPivot U.unrestrictedRoot)
    (Z.completeHighSeed high giantSeedDefault)
    (Z.giantFringeBase high giantSeedDefault E U.giantTags) threshold cut high.bin reserved U.giantTags

variable {U Z C cut threshold E reserved}

theorem new_forests_of_early_run
    (input : SortedInput (sort_family U.regular) n m) (regDefault : Fin U.count)
    (registered : U.giantNames⊆D)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (ss : spare≤n) (cutPositive : 1≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (highBudget : 2*totalEdges U.unrestricted≤(cut+1)*min Z.highDonor₀.length Z.highDonor₁.length)
    (busy : Nat)
    (massBudget : 2*mass (Regular.marked U.marked) (Regular.sizes U.regular)<threshold*(busy+1))
    (space : 2*spare+reserved.length+4*(2*spare)+busy+(threshold+cut)≤n) :
    Nonempty (Z.NativeGiantRound U C cut threshold E reserved) := by
  obtain ⟨Q,eq⟩ := Z.native_high_placement U cut registered highBudget
  have bin : ∀ i u,U.unrestrictedPivot i=some u→
      ∃ x∈excluded (sort_family U.regular) m D,Q.bin i=activeHost p x := by
    intro i u h
    classical
    have giant : i∈U.giantTags := by
      by_cases g : i∈U.giantTags
      · exact g
      · simp [RawLedger.unrestrictedPivot,g] at h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp giant
    refine ⟨slot (sort_family U.regular) m (U.giantNames.get j),
      (excluded_iff _ _ _ _).mpr ⟨U.giantNames.get j,registered (List.get_mem _ _),rfl⟩,?_⟩
    rw [eq]
    simp only [plantedPivotBin,Fin.addCases_left]
  let base := Z.giantFringeBase Q giantSeedDefault E U.giantTags
  obtain ⟨actual⟩ := Z.install_sorted_giants_subset C Q giantSeedDefault input U.giantTags
    U.giantTags_nodup (U.allocatorOrigin regDefault)
    (fun i im => registered (U.allocatorOrigin_inside regDefault i im))
    (fun a am b bm he => U.allocatorOrigin_injective regDefault a b am bm he)
    (by
      intro i im
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
      rw [eq,U.allocatorOrigin_slot]
      simp only [plantedPivotBin,Fin.addCases_left])
    U.unrestrictedRoot U.unrestricted_pivot_exact base
    (Z.giant_fringe_base_nodup Q giantSeedDefault run bin _ U.giantTags_nodup)
    (Z.giant_fringe_base_ends Q giantSeedDefault run bin _) reserved threshold spare busy
    U.unrestricted_giant_size U.unrestricted_giant_root ss cutPositive many host thin
    (by rwa [U.unrestricted_giant_mass]) space
  exact ⟨⟨Q,eq,bin,actual⟩⟩

theorem NativeGiantRound.ordinary_seed_edges
    (A : Z.NativeGiantRound U C cut threshold E reserved)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (i : Fin U.ordinaryCount) :
    Z.fixedSeedBill A.high giantSeedDefault (U.ordinaryTag i)⊆
      (Z.ordinaryStock C A.settled.ledger).edges := by
  intro e em
  obtain ⟨xS,yS⟩ := Z.fixed_seed_debit_fringe A.high giantSeedDefault A.pivot_in_fringe _ e em
  have out {x : Fin (m+1+p)} (hf : x∈Z.fringeLabels) : x∉Z.regLabels := by
    intro xR
    obtain ⟨j,_,u,eq⟩ := Z.block_labels_mem.mp xR
    exact Z.reg_addr_fringe j u (eq.symm ▸ hf)
  have name : Orientation.name (e.low,e.high)=e.val := by
    have le : e.low.val≤e.high.val := Nat.le_of_lt e.property
    rw [Orientation.name,ite_eq_left le]
    rfl
  have free : e∉A.settled.ledger := by
    intro duplicate
    have orig := (A.settled.fringe_only (out xS) (out yS)).mp
      (List.mem_map.mpr ⟨e,duplicate,name.symm⟩)
    obtain ⟨f,fm,eq⟩ := List.mem_map.mp orig
    have same : f=e := Subtype.ext (eq.trans name)
    exact Z.giant_fringe_base_deferred A.high giantSeedDefault run A.pivot_in_fringe
      U.giantTags (U.ordinaryTag_not_giant i) em (same ▸ fm)
  exact OrdinaryPolicy.mem_policy.mpr ⟨mem_debitForest.mpr ⟨Edge.mem_complete _,free⟩,.inl xS⟩

end BHPT.SmallCore.Regular.Layout
