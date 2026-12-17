module
public import BHPT.SmallCoreGiantForestRoster

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable {cut : Nat} {pivot : (i : Fin g)→Option (Fin (F i).order)}
  {roots : (i : Fin g)→Fin (F i).order}
variable (Q : HighPivotPlacement F cut pivot roots Z.highDonor₀ Z.highDonor₁)
  (fallback : Fin (m+1+p))

noncomputable def completeGiantSeed (i : Fin g) :
    PartialEmbedding (F i).graph (Edge.graphComplete (m+1+p)) (seedLive F cut pivot i) :=
  Q.seedEmbedding _ fallback i
    (fun x hx _y hy => Graph.adj_complete.mpr (fun eq => Z.high_donors_apart x hx (eq.symm ▸ hy)))
    (fun j u ju _y hy => Graph.adj_complete.mpr (fun eq => Q.separate j u ju (eq.symm ▸ hy)))

theorem giant_bin_actual (input : SortedInput F n m) (distinct : D.Nodup)
    (binNative : ∀ j∈D, Q.bin j=activeHost p (slot F m j)) :
    ∀ i∈D,(D.filter (fun j => decide (Q.bin j=Q.bin i))).length≤4 := by
  intro i im
  have sub : D.filter (fun j => decide (Q.bin j=Q.bin i))⊆
      (List.finRange g).filter (fun j => decide (slot F m j=slot F m i)) := by
    intro j jm
    obtain ⟨member,eq⟩ := List.mem_filter.mp jm
    have key : Q.bin j=Q.bin i := of_decide_eq_true eq
    rw [binNative j member,binNative i im] at key
    have same : slot F m j=slot F m i := Fin.ext (congrArg (fun a : Fin (m+1+p) => a.val) key)
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true same⟩
  have nd : (D.filter (fun j => decide (Q.bin j=Q.bin i))).Nodup := distinct.filter _
  exact Nat.le_trans (nd.length_le_of_subset sub) (input.four _)

theorem giant_degree_mass_actual (r : (i : Fin g)→Fin (F i).order) :
    mass D (giantOriginalMass F (lowGiantRoster (cut:=cut) pivot r))≤2*mass D (Regular.sizes F) := by
  have h := DegreeLedger.sum_map_le D
    (giantOriginalMass F (lowGiantRoster (cut:=cut) pivot r)) (fun i => 2*Regular.sizes F i)
    (fun i _ => by
      have nd := (List.nodup_append.mp (giant_roster_nodup (cut:=cut) pivot r i)).1
      simpa only [giantOriginalMass,forestCharges,mass,List.map_map,Function.comp_def,Tree.size] using
        forestCharges_mass (F i).graph (lowGiantRoster (cut:=cut) pivot r i) id nd)
  change mass _ _≤mass _ _ at h
  rwa [mass_scale] at h

set_option maxHeartbeats 1300000 in
/-- Actual aggregate-core giant forest. No fictitious guest, prefix
risk, old degree loss, or contact-existence hypothesis remains. -/
theorem install_sorted_giants (input : SortedInput F n m) (distinct : D.Nodup)
    (binNative : ∀ j∈D,Q.bin j=activeHost p (slot F m j))
    (r : (i : Fin g)→Fin (F i).order) (pivotNative : ∀ i∈D,pivot i=some (r i))
    (base : List (Edge (m+1+p))) (baseND : base.Nodup)
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    (reserved : List (Fin (m+1+p))) (threshold spare busy : Nat)
    (giant : ∀ i∈D,GiantPivot (F i) n spare (r i))
    (ss : spare≤n) (cutPositive : 1≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (massBudget : 2*mass D (Regular.sizes F)<threshold*(busy+1))
    (space : 2*spare+reserved.length+4*(2*spare)+busy+(threshold+cut)≤n) :
    Nonempty (Z.GiantForestState C (seedLive F cut pivot) (lowGiantRoster (cut:=cut) pivot r)
      (Z.completeGiantSeed Q fallback) base threshold cut Q.bin reserved D) := by
  apply Z.install_giant_family C _ _ _ base threshold cut D distinct Q.bin reserved r
    (fun i _ => giant_roster_nodup pivot r i) ?_ ?_ baseND baseFringe
    (fun i im _ v => giant_roster_low pivot r i (pivotNative i im) v)
    many host thin (2*spare) busy ?_ (Z.giant_bin_actual Q input distinct binNative) ?_ space
  · intro i im v vm
    change Q.seedImage fallback i v∈Z.fringeLabels
    rcases (mem_seed_live i v).mp vm with h|h
    · rw [Q.seed_at_pivot fallback h,binNative i im]
      exact Z.primary_sub_fringe (List.mem_map.mpr ⟨slot F m i,
        (excluded_iff F m D _).mpr ⟨i,im,rfl⟩,rfl⟩)
    · rw [Q.seed_at_high fallback h]
      have donor := Q.donor.in_union ⟨⟨i,v⟩,h⟩
      exact (Hall.mem_without.mp (Z.donor_sub_outer
        ((List.mem_append.mp donor).elim (fun v => Z.donor0_sub v) (fun v => Z.donor1_sub v)))).1
  · intro i _ j ne v vi u uj eq
    exact Q.cross_seed_same_bin fallback ne vi uj eq
  · intro i im
    exact Nat.le_of_lt (giant_roster_size pivot r i cutPositive (pivotNative i im) n spare
      (input.bounded i) ss (giant i im))
  · exact Nat.lt_of_le_of_lt (giant_degree_mass_actual (D:=D) (pivot:=pivot) (cut:=cut) r) massBudget

end BHPT.SmallCore.Regular.Layout
