module
public import BHPT.SmallCoreAssistedClosedStep

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

abbrev qCost (Q : List (Fin w)) (e : Edge w) :=
  (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0)

theorem mass_append_exact (L M : List α) (f : α→Nat) :
    mass (L++M) f=mass L f+mass M f := by unfold mass; rw [List.map_append,List.sum_append]

namespace ClosedSource
variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

theorem core_graph_exact : T.graph.induce (finalLive U.fixed U.steps)=T.coreGraph := by
  unfold Tree.coreGraph Graph.induce
  congr 1
  apply List.filter_congr
  intro e _
  simp only [U.core_live]

/-- Original core sites which were assigned to Q are exactly the
designated guard and center IDs. Distinct labels are not used as
surrogate source identifiers. -/
theorem source_on_panel {A : Graph w} (f : PartialEmbedding T.graph A (finalLive U.fixed U.steps))
    {Q W : List (Fin w)}
    (g₀ : f.image U.g₀∈Q) (g₁ : f.image U.g₁∈Q)
    (hq : ∀ u∈U.centers,f.image u∈Q) (hw : ∀ u∈donorSites U.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) :
    ((finalLive U.fixed U.steps).filter (fun u => decide (f.image u∈Q))).Perm
      (U.g₀::U.g₁::U.centers) := by
  apply (List.perm_ext_iff_of_nodup (U.live_distinct.filter _) U.sites_nodup).mpr
  intro u
  rw [List.mem_filter]
  constructor
  · rintro ⟨h,hq₀⟩
    rcases U.center_or_donor u h with e|e
    · exact List.mem_cons.mpr (.inl e)
    · rcases e with e|e
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e))
      · rcases e with e|e
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
        · exact False.elim (apart _ (hw u e) (of_decide_eq_true hq₀))
  · intro h
    refine ⟨U.center_bundle_live h,decide_eq_true ?_⟩
    rcases List.mem_cons.mp h with e|e
    · exact e.symm ▸ g₀
    · rcases List.mem_cons.mp e with e|e
      · exact e.symm ▸ g₁
      · exact hq u e

def weightBill {A : Graph w} (f : PartialEmbedding T.graph A (finalLive U.fixed U.steps)) :
    List (Fin w×Nat) := (U.g₀::U.g₁::U.centers).map (fun u => (f.image u,tipCount T u))

theorem weight_bill_mass {A : Graph w} (f : PartialEmbedding T.graph A
    (finalLive U.fixed U.steps)) :
    mass (U.weightBill f) Prod.snd≤3000000*q := by
  unfold weightBill mass
  simpa only [List.map_map,Function.comp_def,mass] using U.raw

/-- Actual host incidences charged by the prescribed original source
degree/leaf-weight ratio, summed over the entire C panel. -/
theorem debit_panel_mass {A : Graph w} (f : PartialEmbedding T.graph A (finalLive U.fixed U.steps))
    {Q W : List (Fin w)} (nd : Q.Nodup)
    (g₀ : f.image U.g₀∈Q) (g₁ : f.image U.g₁∈Q)
    (hq : ∀ u∈U.centers,f.image u∈Q) (hw : ∀ u∈donorSites U.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) :
    n*mass (f.payment (fun _ => true)) (qCost Q)≤100*b*(3000000*q) := by
  let C := U.g₀::U.g₁::U.centers
  have ps := U.source_on_panel f g₀ g₁ hq hw apart
  have bound := q_source_charge f (fun _ => true) U.live_distinct Q nd
    T.coreGraph.degree (fun u _ _ => by rw [U.core_graph_exact]; exact Nat.le_refl _)
  have eq : mass ((finalLive U.fixed U.steps).filter (fun u => decide (f.image u∈Q)))
      T.coreGraph.degree=mass C T.coreGraph.degree := (ps.map _).sum_nat
  rw [eq] at bound
  have thresh : mass C (fun u => n*T.coreGraph.degree u)≤
      mass C (fun u => (100*b)*tipCount T u) :=
    DegreeLedger.sum_map_le _ _ _ (fun u h => (U.threshold u h).2.2)
  rw [mass_scale,mass_scale] at thresh
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound)
    (Nat.le_trans thresh (Nat.mul_le_mul_left _ U.raw))

/-- Actual sitewise weight is determined by the unique original
embedded source owner and is zero at every unused address. -/
theorem weight_bill_at {A : Graph w} (f : PartialEmbedding T.graph A
    (finalLive U.fixed U.steps)) (x : Fin w) (u : Fin T.order) (um : u∈U.g₀::U.g₁::U.centers)
    (atX : f.image u=x) :
    forestLoad (U.weightBill f) x=tipCount T u := by
  let C := U.g₀::U.g₁::U.centers
  have sub : (C.filter (fun i => decide (f.image i=x))).Perm [u] := by
    apply (List.perm_ext_iff_of_nodup (U.sites_nodup.filter _) (by simp)).mpr
    intro i
    rw [List.mem_filter]
    constructor
    · rintro ⟨h,e⟩
      exact List.mem_singleton.mpr (f.injectiveOn (U.center_bundle_live h)
        (U.center_bundle_live um) ((of_decide_eq_true e).trans atX.symm))
    · intro h
      have eq := List.eq_of_mem_singleton h
      subst i
      exact ⟨um,decide_eq_true atX⟩
  have sum := (sub.map (tipCount T)).sum_nat
  rw [DegreeLedger.sum_filter_as_weight] at sum
  change ((U.weightBill f).map (fun row => if row.1=x then row.2 else 0)).sum=_
  unfold weightBill
  rw [List.map_map]
  simpa only [Function.comp_def,decide_eq_true_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,C] using sum

theorem debit_panel_site {A : Graph w} (f : PartialEmbedding T.graph A (finalLive U.fixed U.steps))
    {Q W : List (Fin w)}
    (g₀ : f.image U.g₀∈Q) (g₁ : f.image U.g₁∈Q)
    (hq : ∀ u∈U.centers,f.image u∈Q) (hw : ∀ u∈donorSites U.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) (x : Fin w) (xq : x∈Q) :
    n*(debitTargets (f.payment (fun _ => true)) x).length≤
      100*b*forestLoad (U.weightBill f) x := by
  by_cases on : x∈(finalLive U.fixed U.steps).map f.image
  · obtain ⟨u,uu,atX⟩ := List.mem_map.mp on
    have cost := f.payment_debit_charge (fun _ => true) uu atX
    rw [U.core_graph_exact] at cost
    have um : u∈U.g₀::U.g₁::U.centers := by
      have ps := U.source_on_panel f g₀ g₁ hq hw apart
      exact ps.mem_iff.mp (List.mem_filter.mpr ⟨uu,decide_eq_true (atX.symm ▸ xq)⟩)
    rw [U.weight_bill_at f x u um atX]
    exact Nat.le_trans (Nat.mul_le_mul_left _ cost) (U.threshold u um).2.2
  · have eq := f.payment_debit_zero (fun _ => true)
      (fun u h e => on (List.mem_map.mpr ⟨u,h,e⟩))
    rw [eq]
    simp

end ClosedSource
end BHPT.SmallCore.Assisted
