module
public import BHPT.SmallCoreSelectedSourceCyclic
public import BHPT.SmallCoreExceptionalHeavyFamily

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner
variable {T : Tree} {w : Nat}

/-- Original core coordinates of a physical selection start. Already
scheduled auxiliary sites at arbitrary external labels are fixed.
Already placed donor vertices retain their original ancestry and their
order bound against later sites. The old image is not chosen again. -/
structure HeavyOriginalDate (T : Tree) (H : Graph w) (old : List (Fin T.order))
    (f : PartialEmbedding T.graph H old) where
  root : Fin T.order
  aux : List (Fin T.order)
  donors : List (Fin T.order)
  later : List (Fin T.order)
  selected : List (Fin T.order)
  oldNames : (donors++aux).Perm old
  allCore : ((donors++aux)++later).Perm T.coreLabels
  selectedLater : selected⊆later
  picked : (selected++aux).Nodup
  independent : ∀ u∈selected++aux,∀ v∈selected++aux,¬T.graph.Adj u v
  ordered : later.Pairwise (fun u v=>T.graph.depth root u≤T.graph.depth root v)
  prior : ∀ u∈donors,∀ v∈later,T.graph.depth root u≤T.graph.depth root v

namespace HeavyOriginalDate
variable {H : Graph w} {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    (S : HeavyOriginalDate T H old f)

def done := S.donors.map (fun u=>(u,false))
def todo := S.later.map (fun u=>(u,decide (u∈S.selected)))

@[simp] theorem done_names : S.done.map Prod.fst=S.donors := by
  simp [done,List.map_map,Function.comp_def]

@[simp] theorem todo_names : S.todo.map Prod.fst=S.later := by
  simp [todo,List.map_map,Function.comp_def]

theorem sampled_done : sampled S.done=[] := by simp [sampled,done]

theorem sampled_todo : (sampled S.todo).Perm S.selected := by
  have e : sampled S.todo=S.later.filter (fun u=>decide (u∈S.selected)) := by
    simp [sampled,todo,List.filter_map,List.map_map,Function.comp_def]
  rw [e]
  have all := S.allCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  apply (List.perm_ext_iff_of_nodup (((List.nodup_append.mp all).2.1).filter _)
    (List.nodup_append.mp S.picked).1).mpr
  intro u
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun m=>⟨S.selectedLater m,m⟩⟩

theorem normalized_full :
    (finalLive (S.donors++S.aux) S.todo).Perm T.coreLabels := by
  unfold finalLive
  rw [List.map_reverse,S.todo_names]
  exact ((List.reverse_perm _).append_right _).trans (List.perm_append_comm.trans S.allCore)

/-- Relabel no original vertex or physical image: only reorder the
preexisting domain to match the chronological continuation interface. -/
def normalized : PartialEmbedding T.graph H (S.donors++S.aux) where
  image := f.image
  injectiveOn := fun u v e => f.injectiveOn (S.oldNames.mem_iff.mp u) (S.oldNames.mem_iff.mp v) e
  adjacent := fun u v e => f.adjacent (S.oldNames.mem_iff.mp u) (S.oldNames.mem_iff.mp v) e

theorem canonical_run_order {E : List (Edge w)} {Q W : List (Fin w)}
    {oc core : Nat} (initial : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) S.aux)
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (S.done.map Prod.fst++S.aux))
    (preserve : ∀ u∈S.aux,P.image u=initial.image u)
    (donorImage : ∀ u∈S.donors,P.image u∈W)
    (cap : S.donors.length+S.later.length≤core) (slots : S.selected.length≤oc) :
    ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W)
      (fun u=>decide (u∈S.selected)) S.root initial S.done S.todo P := by
  have all := S.allCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,preserve⟩
  · simpa only [S.done_names,S.todo_names] using all
  · simpa only [done,todo,List.length_map] using cap
  · simpa only [S.sampled_done,List.length_nil,Nat.zero_add,S.sampled_todo.length_eq] using slots
  · simpa only [S.todo_names] using S.ordered
  · simpa only [S.done_names,S.todo_names] using S.prior
  · intro a ha
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ha
    have old : u∈S.donors++S.aux := List.mem_append_left _ um
    have off : u∉S.selected := fun h=>(List.nodup_append.mp all).2.2 _ old _ (S.selectedLater h) rfl
    simp [off]
  · intro a h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro u h
    rw [S.sampled_done] at h
    exact False.elim (List.not_mem_nil h)
  · intro u h
    exact donorImage u (by simpa [donorSites,done,List.filter_map,List.map_map,Function.comp_def] using h)

theorem next_independent (x : Fin T.order) (hx : x∈S.selected) :
    (∀ y∈S.aux,¬T.graph.Adj x y) ∧ (∀ y∈S.selected,¬T.graph.Adj x y) :=
  ⟨fun _ hy=>S.independent _ (List.mem_append_left _ hx) _ (List.mem_append_right _ hy),
   fun _ hy=>S.independent _ (List.mem_append_left _ hx) _ (List.mem_append_left _ hy)⟩

end HeavyOriginalDate

/-- A single/cyclic front has only independent pre-installed auxiliaries;
the native original remaining core program already has the required order. -/
noncomputable def SelectedFront.original_date (S : SelectedFront T w) (H : Graph w) :
    HeavyOriginalDate T H S.fixed (S.seed H) where
  root := S.root
  aux := S.fixed
  donors := []
  later := S.originalRest
  selected := S.selected
  oldNames := .refl _
  allCore := List.perm_append_comm.trans S.original_partition
  selectedLater := by
    intro u um
    exact (orderedForest_perm T S.root _).mem_iff.mpr
      (Hall.mem_without.mpr ⟨S.each (List.mem_append_right _ um),
        fun uf=>(List.nodup_append.mp S.nd).2.2 _ uf _ um rfl⟩)
  picked := List.perm_append_comm.nodup_iff.mpr S.nd
  independent := by
    intro u um v vm
    exact S.independent u (List.perm_append_comm.mem_iff.mp um)
      v (List.perm_append_comm.mem_iff.mp vm)
  ordered := orderedForest_ordered _ _ _
  prior := fun _ h => False.elim (List.not_mem_nil h)

end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {old : List (Fin T.order)} {f : PartialEmbedding T.graph Z.hostGraph old}

def heavy_job_from_original (S : HeavyOriginalDate T Z.hostGraph old f)
    (cell : Fin T.order→List (Fin (m+1+p))) : Z.HeavyDatedJob T where
  old := S.donors++S.aux
  seed := S.normalized
  originalSelected := sampled S.todo
  originalAux := S.aux
  root := S.root
  todo := S.todo
  selectedExact := rfl
  marked := (S.sampled_todo.append_right _).nodup_iff.mpr S.picked
  fixedAux := fun _ h=>List.mem_append_right _ h
  fullCore := S.normalized_full
  cell := cell

theorem heavy_job_selected_exact (S : HeavyOriginalDate T Z.hostGraph old f) (cell) :
    (Z.heavy_job_from_original S cell).originalSelected.Perm S.selected :=
  S.sampled_todo

end BHPT.SmallCore.Regular.Layout
