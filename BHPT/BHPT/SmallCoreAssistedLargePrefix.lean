module
public import BHPT.SmallCoreAssistedLargeSource

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

def fixed : List (Fin T.order) := [X.outside,X.main.g₀,X.main.g₁]

def marker (u : Fin T.order) := decide (u∈X.main.centers)

noncomputable def withinCenters (u : Fin T.order) : Bool :=
  X.main.centers.any (fun c => decide (T.graph.depth X.main.root u≤T.graph.depth X.main.root c))

noncomputable def sourcePrefix : List (Fin T.order) :=
  T.coreLabels.filter (fun u => !decide (u∈X.fixed) && !decide (u∈X.selected) && X.withinCenters u)

noncomputable def prefixOrder := orderedForest T X.main.root X.sourcePrefix

noncomputable def steps : List (CoreMove T.order) :=
  X.prefixOrder.map (fun u => (u,X.marker u))

theorem steps_sites : X.steps.map Prod.fst=X.prefixOrder := by
  simp [steps,List.map_map,Function.comp_def]

theorem center_in_prefix {u : Fin T.order} (um : u∈X.main.centers) : u∈X.sourcePrefix := by
  have nd : (X.fixed++(X.main.centers++X.selected)).Nodup := X.distinct
  have cs := List.nodup_append.mp nd
  have ds := List.nodup_append.mp cs.2.1
  have notFixed : u∉X.fixed := fun h => cs.2.2 u h u (List.mem_append_left _ um) rfl
  have notSelected : u∉X.selected := fun h => ds.2.2 u um u h rfl
  have inside : X.withinCenters u=true := List.any_eq_true.mpr ⟨u,um,decide_eq_true (Nat.le_refl _)⟩
  have core := X.main.core (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ um))
  exact List.mem_filter.mpr ⟨core,by simp [notFixed,notSelected,inside]⟩

theorem fixed_apart {u v : Fin T.order} (um : u∈X.main.centers) (vm : v∈X.fixed) :
    ¬T.graph.Adj u v := by
  have a : u∈X.fixed++(X.main.centers++X.selected) :=
    List.mem_append_right _ (List.mem_append_left _ um)
  have b : v∈X.fixed++(X.main.centers++X.selected) := List.mem_append_left _ vm
  exact U.independent u (X.source a) v (X.source b)

theorem seed_pairwise_apart {u v : Fin T.order} (um : u∈X.fixed) (vm : v∈X.fixed) :
    ¬T.graph.Adj u v := U.independent _ (X.source (List.mem_append_left _ um))
      _ (X.source (List.mem_append_left _ vm))

theorem fixed_distinct : X.fixed.Nodup :=
  (List.nodup_append.mp (show (X.fixed++(X.main.centers++X.selected)).Nodup from X.distinct)).1

/-- Three real fixed placements: one outside-guest original site
and the two current Q guards. They form an independent core set. -/
def seed (H : Graph w) (out a c : Fin w)
    (ha : out≠a) (hc : out≠c) (ac : a≠c) :
    PartialEmbedding T.graph H X.fixed where
  image := fun u => if u=X.outside then out else if u=X.main.g₀ then a else c
  injectiveOn := by
    have nd := X.fixed_distinct
    change [X.outside,X.main.g₀,X.main.g₁].Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    have no0 := Ne.symm nd.1.1
    have no1 := Ne.symm nd.1.2
    have no2 := Ne.symm nd.2.1
    have haS := Ne.symm ha
    have hcS := Ne.symm hc
    have acS := Ne.symm ac
    intro u v um vm eq
    change u∈[X.outside,X.main.g₀,X.main.g₁] at um
    change v∈[X.outside,X.main.g₀,X.main.g₁] at vm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at um vm
    rcases um with a|a|a <;> rcases vm with b|b|b <;> subst u <;> subst v <;> simp_all
  adjacent := fun um vm e => False.elim (X.seed_pairwise_apart um vm e)

theorem sample_roster : (sampled X.steps).Perm X.main.centers := by
  have eq : sampled X.steps=X.prefixOrder.filter X.marker := by
    simp [sampled,steps,List.filter_map,List.map_map,Function.comp_def]
  rw [eq]
  have pn := (orderedForest_perm T X.main.root X.sourcePrefix).nodup_iff.mpr
    ((List.nodup_finRange _).filter _ |>.filter _)
  have cn := (List.nodup_cons.mp (List.nodup_cons.mp X.main.sites_nodup).2).2
  apply (List.perm_ext_iff_of_nodup (pn.filter _) cn).mpr
  intro u
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2,fun h =>
    ⟨(orderedForest_perm T X.main.root X.sourcePrefix).mem_iff.mpr (X.center_in_prefix h),decide_eq_true h⟩⟩

/-- Physically place the actual larger-case guard/center prefix.
Selected K_Z sites are untouched, together with donors deeper than
the final center. The previously installed outside position is not
mistaken for a center of the Q probability law. -/
theorem run_prefix (E : List (Edge w)) (Q W qBan wBan : List (Fin w)) (out a c : Fin w)
    (ha : out≠a) (hc : out≠c) (ac : a≠c) (floor cLoss dLoss fLoss : Nat)
    (room : Room Q W qBan wBan floor X.main.centers.length X.steps.length X.fixed.length cLoss dLoss fLoss)
    (positive : 0<floor)
    (toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈X.fixed,
      (targetsInto E W ((X.seed (debitForest (Edge.graphComplete w) E) out a c ha hc ac).image u)).length≤fLoss) :
    ∃ R : CoreRun T (debitForest (Edge.graphComplete w) E) X.fixed
      (X.seed _ out a c ha hc ac) X.steps,
      R.localStock Q floor ∧ R.addresses Q W qBan wBan := by
  have prefixND : X.prefixOrder.Nodup :=
    (orderedForest_perm T X.main.root X.sourcePrefix).nodup_iff.mpr
      ((List.nodup_finRange _).filter _ |>.filter _)
  have fd : (X.fixed++X.steps.map Prod.fst).Nodup := by
    rw [X.steps_sites]
    refine List.nodup_append.mpr ⟨X.fixed_distinct,prefixND,?_⟩
    intro x xm y ym eq
    subst y
    have hx := (orderedForest_perm T X.main.root X.sourcePrefix).mem_iff.mp ym
    have flags := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
    have first := (Bool.and_eq_true_iff.mp flags.1).1
    simp [xm] at first
  apply build_actual_run room X.marker X.main.root (X.seed _ out a c ha hc ac) X.steps
    (by intro m mm; obtain ⟨u,_,rfl⟩ := List.mem_map.mp mm; rfl)
    fd (by rw [X.steps_sites]; exact orderedForest_ordered _ _ _)
    (Nat.le_refl _) (Nat.le_of_eq X.sample_roster.length_eq) positive
    (fun _ h _ k => X.fixed_apart (of_decide_eq_true h) k)
    (fun _ h _ k => X.main.independent _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (of_decide_eq_true h)))
      _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (of_decide_eq_true k))))
    toQ toW QW fixedRate

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
