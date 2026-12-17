module
public import BHPT.SmallCoreAssistedClosedRoster
public import BHPT.SmallCoreAssistedChronology

@[expose] public section

namespace BHPT.SmallCore.Assisted.ClosedSource

variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

abbrev fixed := [U.g₀,U.g₁]

def marker (u : Fin T.order) : Bool := decide (u∈U.centers)

noncomputable def movable := orderedForest T U.root (maskForest T.coreLabels U.fixed)

noncomputable def steps : List (CoreMove T.order) := U.movable.map (fun x => (x,U.marker x))

@[simp] theorem steps_sites : U.steps.map Prod.fst=U.movable := by
  simp [steps,List.map_map,Function.comp_def]

theorem center_in_movable : U.centers⊆U.movable := by
  intro u uh
  apply (orderedForest_perm T U.root _).mem_iff.mpr
  have s := U.core (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ uh))
  obtain ⟨ha,hb⟩ := List.nodup_cons.mp U.sites_nodup
  obtain ⟨hb,_⟩ := List.nodup_cons.mp hb
  have n0 : u≠U.g₀ := fun e => ha (List.mem_cons_of_mem _ (e ▸ uh))
  have n1 : u≠U.g₁ := fun e => hb (e ▸ uh)
  exact mem_maskForest.mpr ⟨s,by simp [fixed,n0,n1]⟩

theorem live_core : ∀ u,u∈U.steps.map Prod.fst++U.fixed ↔ u∈T.coreLabels := by
  intro u
  rw [U.steps_sites,List.mem_append]
  unfold movable
  rw [(orderedForest_perm T U.root _).mem_iff]
  constructor
  · intro h
    rcases h with h|h
    · exact (mem_maskForest.mp h).1
    · rcases List.mem_cons.mp h with h|h
      · exact U.core (List.mem_cons.mpr (.inl h))
      · exact U.core (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton h))))
  · intro h
    by_cases b : u∈U.fixed
    · exact .inr b
    · exact .inl (mem_maskForest.mpr ⟨h,b⟩)

theorem steps_nd : (U.fixed++U.steps.map Prod.fst).Nodup := by
  rw [U.steps_sites]
  have guardND : U.fixed.Nodup := by
    have N := U.sites_nodup
    simp only [List.nodup_cons] at N ⊢
    exact ⟨fun h => N.1 (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton h))),
      by simp⟩
  refine List.nodup_append.mpr ⟨guardND,
    (orderedForest_perm T U.root _).nodup_iff.mpr
      (maskForest_nodup ((List.nodup_finRange _).filter _)),?_⟩
  intro u h v hc e
  subst v
  exact (mem_maskForest.mp ((orderedForest_perm T U.root _).mem_iff.mp hc)).2 h

theorem steps_center_list : (sampled U.steps).Perm U.centers := by
  have nd : U.movable.Nodup :=
    (orderedForest_perm T U.root _).nodup_iff.mpr
      (maskForest_nodup ((List.nodup_finRange _).filter _))
  have eq : sampled U.steps=U.movable.filter U.marker := by
    simp [sampled,steps,List.filter_map,List.map_map,Function.comp_def]
  rw [eq]
  apply (List.perm_ext_iff_of_nodup (nd.filter _)
    (List.nodup_cons.mp (List.nodup_cons.mp U.sites_nodup).2).2).mpr
  intro u
  simp only [List.mem_filter,marker,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨U.center_in_movable h,h⟩⟩

/-- Compile all actual core sites with the certified independent
center set and the two real fixed guard addresses. The only dynamic
inputs are numerical room in the actual panels and actual contact
bounds in the previous core debit graph. -/
theorem choose_core_run (E : List (Edge w)) (Q W qBan wBan : List (Fin w))
    (a c : Fin w) (apart : a≠c) (floor cLoss dLoss fLoss : Nat)
    (N : Room Q W qBan wBan floor U.centers.length U.steps.length U.fixed.length cLoss dLoss fLoss)
    (floor0 : 0<floor)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (aRate : (targetsInto E W a).length≤fLoss)
    (cFixedRate : (targetsInto E W c).length≤fLoss) :
    ∃ R : CoreRun T (debitForest (Edge.graphComplete w) E) U.fixed
          (U.seedGuards _ a c apart) U.steps,
      R.localStock Q floor ∧ R.addresses Q W qBan wBan := by
  apply build_actual_run N U.marker U.root (U.seedGuards _ a c apart) U.steps
  · intro m mm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mm
    rfl
  · exact U.steps_nd
  · rw [U.steps_sites]
    exact orderedForest_ordered T U.root _
  · exact Nat.le_refl _
  · exact Nat.le_of_eq U.steps_center_list.length_eq
  · exact floor0
  · intro x xm u um
    have s : x∈U.centers := of_decide_eq_true xm
    exact U.independent x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ s)) u
      (by
        rcases List.mem_cons.mp um with h|h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton h)))))
  · intro x xm u um
    exact U.independent x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (of_decide_eq_true xm))) u
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (of_decide_eq_true um)))
  · exact qRate
  · exact dRate
  · exact cRate
  · intro u um
    rcases List.mem_cons.mp um with h|h
    · subst u; simpa using aRate
    · have eq := List.eq_of_mem_singleton h
      subst u; simpa using cFixedRate

end BHPT.SmallCore.Assisted.ClosedSource
