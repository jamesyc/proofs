module
public import BHPT.SmallCoreAssistedLargeStep
public import BHPT.SmallCoreAssistedClosedCharge

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

theorem live_exact (u : Fin T.order) : u∈finalLive X.fixed X.steps ↔ u∈X.sourcePrefix++X.fixed := by
  rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse,X.steps_sites,
    List.mem_append,prefixOrder,(orderedForest_perm T X.main.root X.sourcePrefix).mem_iff]

theorem prefix_live_distinct : (finalLive X.fixed X.steps).Nodup := by
  unfold finalLive
  rw [List.map_reverse,X.steps_sites]
  apply List.nodup_append.mpr
  refine ⟨(List.reverse_perm _).nodup_iff.mpr
    ((orderedForest_perm T X.main.root X.sourcePrefix).nodup_iff.mpr
      ((List.nodup_finRange _).filter _ |>.filter _)),X.fixed_distinct,?_⟩
  intro u um v vm eq
  subst v
  have h := (orderedForest_perm T X.main.root X.sourcePrefix).mem_iff.mp (List.mem_reverse.mp um)
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1).1
  simp [vm] at h

theorem prefix_live_core (u : Fin T.order) (h : u∈finalLive X.fixed X.steps) :
    u∈T.coreLabels := by
  rcases List.mem_append.mp ((X.live_exact u).mp h) with pre|fix
  · exact (List.mem_filter.mp pre).1
  · exact U.core (X.source (List.mem_append_left _ fix))

theorem core_bundle_live (u : Fin T.order) (h : u∈X.fixed++X.main.centers) :
    u∈finalLive X.fixed X.steps := by
  apply (X.live_exact u).mpr
  exact (List.mem_append.mp h).elim (List.mem_append_right _) (fun hu =>
    List.mem_append_left _ (X.center_in_prefix hu))

theorem prefix_degree_le (u : Fin T.order) :
    (T.graph.induce (finalLive X.fixed X.steps)).degree u≤T.coreGraph.degree u := by
  let L := finalLive X.fixed X.steps
  let first := (T.graph.induce L).edges.filter (fun e => decide (u=e.low ∨ u=e.high))
  let last := T.coreGraph.edges.filter (fun e => decide (u=e.low ∨ u=e.high))
  change first.length≤last.length
  have nd : first.Nodup := (T.graph.induce L).nodup.filter _
  apply nd.length_le_of_subset
  intro e em
  have h := List.mem_filter.mp em
  have h₁ := List.mem_filter.mp h.1
  have both := Bool.and_eq_true_iff.mp h₁.2
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h₁.1,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (X.prefix_live_core _ (of_decide_eq_true both.1)),
      decide_eq_true (X.prefix_live_core _ (of_decide_eq_true both.2))⟩⟩,h.2⟩

/-- No count of graph placements is guessed: the Q rows use exactly the
two native guard IDs and all native center IDs. In particular the fixed
outside source and the interleaved donor sites carry no charge to Q. -/
theorem source_on_panel {A : Graph w}
    (f : PartialEmbedding T.graph A (finalLive X.fixed X.steps))
    {Q W : List (Fin w)}
    (outside : f.image X.outside∉Q)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q) (hw : ∀ u∈donorSites X.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) :
    ((finalLive X.fixed X.steps).filter (fun u => decide (f.image u∈Q))).Perm
      (X.main.g₀::X.main.g₁::X.main.centers) := by
  apply (List.perm_ext_iff_of_nodup (X.prefix_live_distinct.filter _) X.main.sites_nodup).mpr
  intro u
  rw [List.mem_filter]
  constructor
  · rintro ⟨h,qu⟩
    rcases X.main_or_donor u h with src|donor
    · change u∈X.outside::(X.main.g₀::X.main.g₁::X.main.centers) at src
      exact (List.mem_cons.mp src).resolve_left (fun eq => outside (eq ▸ of_decide_eq_true qu))
    · exact False.elim (apart _ (hw _ donor) (of_decide_eq_true qu))
  · intro core
    have loc : u∈X.fixed++X.main.centers :=
      List.mem_cons_of_mem _ core
    refine ⟨X.core_bundle_live _ loc,decide_eq_true ?_⟩
    rcases List.mem_cons.mp core with rfl|core
    · exact g₀
    · rcases List.mem_cons.mp core with rfl|core
      · exact g₁
      · exact hq u core

def weightBill {A : Graph w} (f : PartialEmbedding T.graph A (finalLive X.fixed X.steps)) :
    List (Fin w×Nat) := (X.main.g₀::X.main.g₁::X.main.centers).map (fun u => (f.image u,tipCount T u))

theorem weight_bill_mass {A : Graph w} (f : PartialEmbedding T.graph A (finalLive X.fixed X.steps)) :
    mass (X.weightBill f) Prod.snd≤3000000*p := by
  unfold weightBill mass
  simpa only [List.map_map,Function.comp_def,mass] using X.main.raw

theorem debit_panel_mass {A : Graph w}
    (f : PartialEmbedding T.graph A (finalLive X.fixed X.steps))
    {Q W : List (Fin w)} (nd : Q.Nodup) (outside : f.image X.outside∉Q)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q) (hw : ∀ u∈donorSites X.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) :
    n*mass (f.payment (fun _ => true)) (qCost Q)≤100*b*(3000000*p) := by
  let C := X.main.g₀::X.main.g₁::X.main.centers
  have ps := X.source_on_panel f outside g₀ g₁ hq hw apart
  have bound := q_source_charge f (fun _ => true) X.prefix_live_distinct Q nd
    T.coreGraph.degree (fun u _ _ => X.prefix_degree_le u)
  have eq : mass ((finalLive X.fixed X.steps).filter (fun u => decide (f.image u∈Q)))
      T.coreGraph.degree=mass C T.coreGraph.degree := (ps.map _).sum_nat
  rw [eq] at bound
  have thresh : mass C (fun u => n*T.coreGraph.degree u)≤
      mass C (fun u => (100*b)*tipCount T u) :=
    DegreeLedger.sum_map_le _ _ _ (fun u h => (X.main.threshold u h).2.2)
  rw [mass_scale,mass_scale] at thresh
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound)
    (Nat.le_trans thresh (Nat.mul_le_mul_left _ X.main.raw))

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
