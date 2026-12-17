module
public import BHPT.SmallCoreExceptionalSingleHistory
public import BHPT.SmallCoreAssistedChronology

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

/-- A source-level selected continuation contains only original
core names, with preassigned original auxiliary positions. The
already-paid direct leaves are not treated as core vertices. -/
structure SelectedFront (T : Tree) (w : Nat) where
  root : Fin T.order
  fixed : List (Fin T.order)
  selected : List (Fin T.order)
  each : (fixed++selected)⊆T.coreLabels
  nd : (fixed++selected).Nodup
  independent : ∀ u∈fixed++selected,∀ v∈fixed++selected,¬T.graph.Adj u v
  image : Fin T.order→Fin w
  injectiveOn : ∀ u∈fixed,∀ v∈fixed,image u=image v→u=v

namespace SelectedFront
variable {T : Tree} {w : Nat} (S : SelectedFront T w)

def seed (H : Graph w) : PartialEmbedding T.graph H S.fixed where
  image := S.image
  injectiveOn := fun {u v} h k e => S.injectiveOn u h v k e
  adjacent := fun a b edge => False.elim (S.independent _ (List.mem_append_left _ a) _
    (List.mem_append_left _ b) edge)

noncomputable def originalRest : List (Fin T.order) :=
  orderedForest T S.root (Hall.without T.coreLabels S.fixed)

def marker (u : Fin T.order) : Bool := decide (u∈S.selected)

noncomputable def ordered : List (CoreMove T.order) :=
  S.originalRest.map (fun u => (u,S.marker u))

theorem ordered_names : S.ordered.map Prod.fst=S.originalRest := by
  simp [ordered,List.map_map,Function.comp_def]

theorem original_partition : (S.originalRest++S.fixed).Perm T.coreLabels := by
  have pn : S.originalRest.Nodup := (orderedForest_perm T S.root (Hall.without T.coreLabels S.fixed)).nodup_iff.mpr (List.nodup_finRange _ |>.filter _ |>.filter _)
  have nd : (S.originalRest++S.fixed).Nodup := by
    refine List.nodup_append.mpr ⟨pn,(List.nodup_append.mp S.nd).1,?_⟩
    intro a am b bm eq
    subst b
    exact (Hall.mem_without.mp ((orderedForest_perm T S.root _).mem_iff.mp am)).2 bm
  apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr
  intro u
  rw [List.mem_append,originalRest,(orderedForest_perm T S.root _).mem_iff,Hall.mem_without]
  exact ⟨fun h => h.elim And.left (fun a => S.each (List.mem_append_left _ a)),
    fun h => by by_cases uFixed : u∈S.fixed; exact .inr uFixed; exact .inl ⟨h,uFixed⟩⟩

theorem selected_exact : (sampled S.ordered).Perm S.selected := by
  have filtered : sampled S.ordered=S.originalRest.filter S.marker := by
    simp [sampled,ordered,List.filter_map,List.map_map,Function.comp_def]
  rw [filtered]
  have nd₀ := (List.nodup_append.mp (S.original_partition.nodup_iff.mpr
    ((List.nodup_finRange _).filter _))).1
  have b := (List.nodup_append.mp S.nd).2.1
  apply (List.perm_ext_iff_of_nodup (nd₀.filter _) b).mpr
  intro u
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    have away : u∉S.fixed := fun m => (List.nodup_append.mp S.nd).2.2 u m u h rfl
    exact ⟨(orderedForest_perm T S.root _).mem_iff.mpr (Hall.mem_without.mpr
      ⟨S.each (List.mem_append_right _ h),away⟩),decide_eq_true h⟩

/-- Start an actual native selected/core choice program from all the
genuine preassigned original sites. The program includes every remaining
core site in parent-first order and exposes the entire physical
candidate set at each selected choice. -/
theorem initial_run (E : List (Edge w)) (Q W qBan wBan : List (Fin w))
    (floor cLoss dLoss fLoss : Nat)
    (room : Assisted.Room Q W qBan wBan floor S.selected.length S.ordered.length S.fixed.length
      cLoss dLoss fLoss)
    (positive : 0<floor)
    (toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈S.fixed,(targetsInto E W (S.image u)).length≤fLoss) :
    ∃ R : CoreRun T (debitForest (Edge.graphComplete w) E) S.fixed (S.seed _) S.ordered,
      R.localStock Q floor ∧ R.addresses Q W qBan wBan := by
  apply build_actual_run room S.marker S.root (S.seed _) S.ordered
    (by intro row h;obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; rfl) ?_ ?_
    (Nat.le_refl _) (Nat.le_of_eq S.selected_exact.length_eq) positive
    (fun u um v vm => S.independent _ (List.mem_append_right _ (of_decide_eq_true um))
      _ (List.mem_append_left _ vm))
    (fun u um v vm => S.independent _ (List.mem_append_right _ (of_decide_eq_true um))
      _ (List.mem_append_right _ (of_decide_eq_true vm)))
    toQ toW QW fixedRate
  · rw [S.ordered_names]
    exact List.perm_append_comm.nodup_iff.mp (S.original_partition.nodup_iff.mpr
      ((List.nodup_finRange _).filter _))
  · rw [S.ordered_names]
    exact orderedForest_ordered _ _ _

end SelectedFront

namespace AuxMenu
variable {F : Fin w→Tree} {Z : List (Fin w)} {n b K q p J : Nat} (M : AuxMenu F Z n b K q p J)

/-- Same original single root already used for the cut, with no reuse
of any direct leaf as a selected root. -/
def single_front {x : Fin w} (hx : x∈M.labelList .single) {P : List (Fin w)}
    (S : PeelStar (F x) x P) (L : List (Fin (F x).order))
    (r : S.root∈(M.original x ((M.in_group x .single).mp hx).1).roster)
    (l : L⊆(M.original x ((M.in_group x .single).mp hx).1).roster) (nd : L.Nodup)
    (fresh : S.root∉L) : SelectedFront (F x) w where
  root := S.root
  fixed := [S.root]
  selected := L
  each := fun _ h => (M.original x ((M.in_group x .single).mp hx).1).core
    ((List.mem_cons.mp h).elim (fun e => e.symm ▸ r) (fun h => l h))
  nd := List.nodup_cons.mpr ⟨fresh,nd⟩
  independent := fun u h v k =>
    (M.original x ((M.in_group x .single).mp hx).1).independent u
      ((List.mem_cons.mp h).elim (fun e => e.symm ▸ r) (fun h => l h)) v
      ((List.mem_cons.mp k).elim (fun e => e.symm ▸ r) (fun h => l h))
  image := S.embed.image
  injectiveOn := fun _u hu _v hv eq => S.embed.injectiveOn
    (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton hu)))
    (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton hv))) eq

end AuxMenu
end BHPT.SmallCore.ExceptionalSelected
