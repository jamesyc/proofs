module
public import BHPT.SmallCoreUnrestrictedCensus

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family h} {n spare T₀ T : Nat} {ε : Rat} (U : RawLedger F n spare T₀ T ε)
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G (sort_family U.regular) D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)

abbrev plantedPivotBin (i : Fin (U.giantNames.length+U.ordinaryCount)) : Fin (m+1+p) :=
  Fin.addCases (fun j => activeHost p (slot (sort_family U.regular) m (U.giantNames.get j)))
    (fun _ => ⟨0,by omega⟩) i

theorem native_high_placement (cut : Nat) (registered : U.giantNames⊆D)
    (room : 2*totalEdges U.unrestricted≤(cut+1)*min Z.highDonor₀.length Z.highDonor₁.length) :
    ∃ Q : HighPivotPlacement U.unrestricted cut U.unrestrictedPivot U.unrestrictedRoot
        Z.highDonor₀ Z.highDonor₁,
      Q.bin=(plantedPivotBin (m:=m) (p:=p) U) := by
  obtain ⟨planted⟩ := place_high_vertices U.unrestricted cut
    (keepNonpivot U.unrestricted U.unrestrictedPivot) U.unrestrictedRoot
    Z.highDonor₀ Z.highDonor₁ Z.high_donors_nodup.1 Z.high_donors_nodup.2 Z.high_donors_apart room
  refine ⟨⟨planted,(plantedPivotBin (m:=m) (p:=p) U),?_⟩,rfl⟩
  intro i u h
  classical
  have giant : i∈U.giantTags := by
    by_cases g : i∈U.giantTags
    · exact g
    · simp [RawLedger.unrestrictedPivot,g] at h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp giant
  have jm := registered (List.get_mem U.giantNames j)
  have x := (excluded_iff (sort_family U.regular) m D _).mpr ⟨U.giantNames.get j,jm,rfl⟩
  simpa only [plantedPivotBin,Fin.addCases_left] using Z.excluded_outside_high_donors x

theorem native_high_then_giants
    (input : SortedInput (sort_family U.regular) n m) (regDefault : Fin U.count)
    (registered : U.giantNames⊆D)
    (cut threshold busy : Nat) (base : List (Edge (m+1+p))) (baseND : base.Nodup)
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    (reserved : List (Fin (m+1+p)))
    (ss : spare≤n) (cutPositive : 1≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (highBudget : 2*totalEdges U.unrestricted≤(cut+1)*min Z.highDonor₀.length Z.highDonor₁.length)
    (massBudget : 2*mass (Regular.marked U.marked) (Regular.sizes U.regular)<threshold*(busy+1))
    (space : 2*spare+reserved.length+4*(2*spare)+busy+(threshold+cut)≤n) :
    ∃ Q : HighPivotPlacement U.unrestricted cut U.unrestrictedPivot U.unrestrictedRoot
        Z.highDonor₀ Z.highDonor₁,
      Q.bin=(plantedPivotBin (m:=m) (p:=p) U) ∧
        Nonempty (Z.GiantForestState C (seedLive U.unrestricted cut U.unrestrictedPivot)
          (lowGiantRoster (cut:=cut) U.unrestrictedPivot U.unrestrictedRoot)
          (Z.completeHighSeed Q ⟨0,by omega⟩) base threshold cut Q.bin reserved U.giantTags) := by
  obtain ⟨Q,eq⟩ := Z.native_high_placement U cut registered highBudget
  refine ⟨Q,eq,Z.install_sorted_giants_subset C Q ⟨0,by omega⟩ input U.giantTags
    U.giantTags_nodup (U.allocatorOrigin regDefault)
    (fun i im => registered (U.allocatorOrigin_inside regDefault i im))
    (fun a am b bm he => U.allocatorOrigin_injective regDefault a b am bm he)
    ?_ U.unrestrictedRoot U.unrestricted_pivot_exact base baseND baseFringe reserved
    threshold spare busy U.unrestricted_giant_size U.unrestricted_giant_root ss cutPositive
    many host thin (by rwa [U.unrestricted_giant_mass]) space⟩
  intro i im
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
  rw [eq,U.allocatorOrigin_slot]
  simp only [plantedPivotBin,Fin.addCases_left]

end BHPT.SmallCore.Regular.Layout
