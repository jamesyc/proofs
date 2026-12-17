module
public import BHPT.SmallCoreGiantForestHandoff

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable {J : Family k} {cut : Nat} {pivot : (i : Fin k)→Option (Fin (J i).order)}
  {roots : (i : Fin k)→Fin (J i).order}
variable (Q : HighPivotPlacement J cut pivot roots Z.highDonor₀ Z.highDonor₁)
  (fallback : Fin (m+1+p))

/-- The high placement ranges over the unrestricted original roster J,
not over the regular allocator's active-plus-giant list F. -/
noncomputable def completeHighSeed (i : Fin k) :
    PartialEmbedding (J i).graph (Edge.graphComplete (m+1+p)) (seedLive J cut pivot i) :=
  Q.seedEmbedding _ fallback i
    (fun x hx _y hy => Graph.adj_complete.mpr (fun eq => Z.high_donors_apart x hx (eq.symm ▸ hy)))
    (fun j u ju _y hy => Graph.adj_complete.mpr (fun eq => Q.separate j u ju (eq.symm ▸ hy)))

/-- In Near the layout-excluded list can contain heavy paired guests.
Only actual flagged giant IDs belong in the high/pivot forest history. -/
theorem install_sorted_giants_subset (input : SortedInput F n m)
    (Dg : List (Fin k)) (nd : Dg.Nodup) (origin : Fin k→Fin g)
    (inc : ∀ j∈Dg,origin j∈D)
    (inject : ∀ a∈Dg,∀ b∈Dg,origin a=origin b→a=b)
    (binNative : ∀ j∈Dg,Q.bin j=activeHost p (slot F m (origin j)))
    (r : (i : Fin k)→Fin (J i).order) (pivotNative : ∀ i∈Dg,pivot i=some (r i))
    (base : List (Edge (m+1+p))) (baseND : base.Nodup)
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    (reserved : List (Fin (m+1+p))) (threshold spare busy : Nat)
    (fits : ∀ i∈Dg,(J i).size≤n)
    (giant : ∀ i∈Dg,GiantPivot (J i) n spare (r i))
    (ss : spare≤n) (cutPositive : 1≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (massBudget : 2*mass Dg (Regular.sizes J)<threshold*(busy+1))
    (space : 2*spare+reserved.length+4*(2*spare)+busy+(threshold+cut)≤n) :
    Nonempty (Z.GiantForestState C (seedLive J cut pivot) (lowGiantRoster (cut:=cut) pivot r)
      (Z.completeHighSeed Q fallback) base threshold cut Q.bin reserved Dg) := by
  have few (i : Fin k) (im : i∈Dg) : (Dg.filter (fun j => decide (Q.bin j=Q.bin i))).length≤4 := by
    let L := Dg.filter (fun j => decide (Q.bin j=Q.bin i))
    have ndL : L.Nodup := nd.filter _
    have ndM : (L.map origin).Nodup := by
      apply List.pairwise_map.mpr
      exact ndL.imp_of_mem (fun {a b} am bm ne eq =>
        ne (inject a (List.mem_filter.mp am).1 b (List.mem_filter.mp bm).1 eq))
    have incl : L.map origin ⊆ (List.finRange g).filter
        (fun j => decide (slot F m j=slot F m (origin i))) := by
      intro j hj
      obtain ⟨a,al,rfl⟩ := List.mem_map.mp hj
      obtain ⟨am,eq⟩ := List.mem_filter.mp al
      have key : Q.bin a=Q.bin i := of_decide_eq_true eq
      rw [binNative a am,binNative i im] at key
      have eq' : slot F m (origin a)=slot F m (origin i) :=
        Fin.ext (congrArg (fun x : Fin (m+1+p) => x.val) key)
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true eq'⟩
    have h := Nat.le_trans (ndM.length_le_of_subset incl) (input.four (slot F m (origin i)))
    simpa only [List.length_map] using h
  have fringe (i : Fin k) (im : i∈Dg) (v : Fin (J i).order) (vm : v∈seedLive J cut pivot i) :
      (Z.completeHighSeed Q fallback i).image v∈Z.fringeLabels := by
    change Q.seedImage fallback i v∈Z.fringeLabels
    rcases (mem_seed_live i v).mp vm with h|h
    · rw [Q.seed_at_pivot fallback h,binNative i im]
      exact Z.primary_sub_fringe (List.mem_map.mpr ⟨slot F m (origin i),
        (excluded_iff F m D _).mpr ⟨origin i,inc i im,rfl⟩,rfl⟩)
    · rw [Q.seed_at_high fallback h]
      have donor := Q.donor.in_union ⟨⟨i,v⟩,h⟩
      exact (Hall.mem_without.mp (Z.donor_sub_outer
        ((List.mem_append.mp donor).elim (fun v => Z.donor0_sub v) (fun v => Z.donor1_sub v)))).1
  exact Z.install_giant_family C _ _ _ base threshold cut Dg nd Q.bin reserved r
    (fun i _ => giant_roster_nodup pivot r i) fringe
    (fun _ _ _ ne _ vi _ uj eq => Q.cross_seed_same_bin fallback ne vi uj eq)
    baseND baseFringe (fun i im _ v => giant_roster_low pivot r i (pivotNative i im) v)
    many host thin (2*spare) busy
    (fun i im => Nat.le_of_lt (giant_roster_size pivot r i cutPositive
      (pivotNative i im) n spare (fits i im) ss (giant i im))) few
    (Nat.lt_of_le_of_lt (giant_degree_mass_actual (D:=Dg) (pivot:=pivot) (cut:=cut) r) massBudget) space

variable {Z C Q fallback}

theorem ordinary_high_not_giant_fixed {Dg : List (Fin k)} {i : Fin k}
    (ordinary : i∉Dg) (v : {site // site∈highSites J cut (keepNonpivot J pivot)})
    (owner : v.val.1=i) (j : Fin k) (jm : j∈Dg) :
    Q.donor.image v∉(seedLive J cut pivot j).map (Z.completeHighSeed Q fallback j).image := by
  intro planted
  obtain ⟨u,um,eq⟩ := List.mem_map.mp planted
  change Q.seedImage fallback j u=Q.donor.image v at eq
  rcases (mem_seed_live j u).mp um with p|h
  · rw [Q.seed_at_pivot fallback p] at eq
    exact Q.separate j u p (eq.symm ▸ Q.donor.in_union v)
  · rw [Q.seed_at_high fallback h] at eq
    have key := congrArg (fun t => t.val.1) (Q.donor.injective eq)
    exact ordinary (key.trans owner ▸ jm)

theorem giant_to_ordinary_high_fresh {Dg : List (Fin k)}
    {r : (i : Fin k)→Fin (J i).order} {E : List (Edge (m+1+p))}
    {threshold : Nat} {reserved : List (Fin (m+1+p))}
    (S : Z.GiantForestState C (seedLive J cut pivot) (lowGiantRoster (cut:=cut) pivot r)
      (Z.completeHighSeed Q fallback) E threshold cut Q.bin reserved Dg)
    (baseFringe : ∀ e∈E,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    {i : Fin k} (ordinary : i∉Dg)
    (v : {site // site∈highSites J cut (keepNonpivot J pivot)}) (owner : v.val.1=i) :
    ∀ x∈Z.regLabels,(Z.ordinaryStock C S.ledger).Adj x (Q.donor.image v) := by
  have donor := Q.donor.in_union v
  have fringe := (Hall.mem_without.mp (Z.donor_sub_outer
    ((List.mem_append.mp donor).elim (fun v => Z.donor0_sub v) (fun v => Z.donor1_sub v)))).1
  intro _x xm
  exact S.cross_fresh baseFringe xm fringe (.inr (ordinary_high_not_giant_fixed ordinary v owner))

end BHPT.SmallCore.Regular.Layout
