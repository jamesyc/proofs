module
public import BHPT.SmallCoreNativeGiantRound

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem exceptional_fringe {y : Fin (m+1+p)} (ym : y∈Z.exceptionalLabels) : y∈Z.fringeLabels :=
  Z.exceptional_palette_partition.mem_iff.mp (List.mem_append_right _
    (List.mem_append_right _ ym))

theorem exceptional_outside_high {y : Fin (m+1+p)} (ym : y∈Z.exceptionalLabels) :
    y∉Z.highLabels :=
  fun h => Z.high_outside_outer h (List.mem_append_left _ ym)

theorem exceptional_outside_primary {y : Fin (m+1+p)} (ym : y∈Z.exceptionalLabels) :
    y∉primaryLabels F m p D :=
  fun h => Z.primary_outside_outer h (List.mem_append_left _ ym)

theorem exceptional_no_internal {x y : Fin (m+1+p)} (ym : y∈Z.exceptionalLabels) :
    Orientation.name (x,y)∉Z.internalNames := by
  intro hit
  obtain ⟨B,bm,_,_,v,vm,_,vy⟩ := Z.internal_support hit
  rcases List.mem_append.mp ym with active|passive
  · obtain ⟨u,ud,eq⟩ := List.mem_map.mp active
    have same : v=u := Fin.ext (congrArg (fun a : Fin (m+1+p) => a.val) (vy.trans eq.symm))
    have nd := (List.nodup_append.mp (Z.original_labels.nodup_iff.mpr (List.nodup_finRange _))).2.1
    have rows := (List.nodup_append.mp nd).2.2
    have part : v∈Z.chosen.donors.flatten++Z.chosen.regular.flatten := by
      have h := List.mem_flatten_of_mem bm vm
      rw [List.flatten_append] at h
      exact h
    exact rows v part u ud same
  · obtain ⟨u,_,eq⟩ := List.mem_map.mp passive
    have val := congrArg (fun a : Fin (m+1+p) => a.val) (vy.trans eq.symm)
    change v.val=m+1+u.val at val
    have lt := v.isLt
    omega

variable {J : Family k} {cut : Nat} {pivot : (i : Fin k)→Option (Fin (J i).order)}
  {roots : (i : Fin k)→Fin (J i).order}
  (Q : HighPivotPlacement J cut pivot roots Z.highDonor₀ Z.highDonor₁)
  (fallback : Fin (m+1+p))
  (validBin : ∀ i u,pivot i=some u→∃ x∈excluded F m D,Q.bin i=activeHost p x)

include validBin in
theorem exceptional_outside_fixed {y : Fin (m+1+p)} (ym : y∈Z.exceptionalLabels) (i : Fin k) :
    y∉(seedLive J cut pivot i).map (Z.completeHighSeed Q fallback i).image := by
  intro fixed
  obtain ⟨x,xm,eq⟩ := List.mem_map.mp fixed
  change Q.seedImage fallback i x=y at eq
  rcases (mem_seed_live i x).mp xm with hp|hh
  · rw [Q.seed_at_pivot fallback hp] at eq
    obtain ⟨r,rm,key⟩ := validBin i x hp
    exact Z.exceptional_outside_primary ym (List.mem_map.mpr ⟨r,rm,key.symm.trans eq⟩)
  · rw [Q.seed_at_high fallback hh] at eq
    exact Z.exceptional_outside_high ym (eq ▸ Q.donor.in_union ⟨⟨i,x⟩,hh⟩)

variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {r : (i : Fin k)→Fin (J i).order}
  {threshold : Nat} {E : List (Edge (m+1+p))} {reserved : List (Fin (m+1+p))} {ids : List (Fin k)}
  (S : Z.GiantForestState C (seedLive J cut pivot) (lowGiantRoster (cut:=cut) pivot r)
    (Z.completeHighSeed Q fallback) (Z.giantFringeBase Q fallback E ids) threshold cut Q.bin reserved ids)

include validBin in
theorem exceptional_to_high_available
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x y : Fin (m+1+p)} (xh : x∈Z.highLabels) (ye : y∈Z.exceptionalLabels) :
    (Z.ordinaryStock C S.ledger).Adj x y := by
  have xf : x∈Z.fringeLabels := (Hall.mem_without.mp (Z.donor_sub_outer
    ((List.mem_append.mp xh).elim (fun p => Z.donor0_sub p) (fun p => Z.donor1_sub p)))).1
  have yf := Z.exceptional_fringe ye
  have out {x : Fin (m+1+p)} (hf : x∈Z.fringeLabels) : x∉Z.regLabels := by
    intro xr
    obtain ⟨j,_,u,eq⟩ := Z.block_labels_mem.mp xr
    exact Z.reg_addr_fringe j u (eq.symm ▸ hf)
  have ne : x≠y := fun eq => Z.exceptional_outside_high ye (eq ▸ xh)
  have free : Orientation.name (x,y)∉S.ledger.map Subtype.val := by
    intro paid
    have old := (S.fringe_only (out xf) (out yf)).mp paid
    change Orientation.name (x,y)∈((Z.fringeInternalDebits++E)++Z.giantSeedDebits Q fallback ids).map Subtype.val at old
    rw [List.map_append,List.mem_append] at old
    rcases old with early|giant
    · rw [List.map_append,List.mem_append] at early
      rcases early with int|sp
      · obtain ⟨e,em,eq⟩ := List.mem_map.mp int
        exact Z.exceptional_no_internal ye (Z.hit_internal_name (List.mem_map.mpr ⟨e,Z.fringe_internal_sub em,eq⟩))
      · exact EarlyRun.no_high Z run xh sp
    · obtain ⟨e,ep,k⟩ := List.mem_map.mp giant
      obtain ⟨i,_,em⟩ := List.mem_flatMap.mp ep
      obtain ⟨_,_,u,um,_,uy,_⟩ := (Z.completeHighSeed Q fallback i).payment_contact _
        (List.mem_map.mpr ⟨e,em,k⟩)
      exact Z.exceptional_outside_fixed Q fallback validBin ye i (List.mem_map.mpr ⟨u,um,uy⟩)
  exact OrdinaryPolicy.preserves_cut xf (debit_adj_of_fresh_name _ ne free)

include validBin in
theorem exceptional_to_regular_available
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {y : Fin (m+1+p)} (ye : y∈Z.exceptionalLabels) {x : Fin (m+1+p)} (xr : x∈Z.regLabels) :
    (Z.ordinaryStock C S.ledger).Adj y x :=
  Graph.adj_symm _ (S.cross_fresh (Z.giant_fringe_base_ends Q fallback run validBin ids)
    xr (Z.exceptional_fringe ye) (.inr (fun i _ => Z.exceptional_outside_fixed Q fallback validBin ye i)))

end BHPT.SmallCore.Regular.Layout
