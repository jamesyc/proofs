module
public import BHPT.SmallCoreForestCompose
public import BHPT.SmallCoreExceptionalSpreadGreedy
public import BHPT.SmallCoreAssistedChronology

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted

/-- Split the original rooted site order at the final marked member of
an exact filtered lead. Positions that did not pass the filter
(such as donor parents) before that member remain in the physical
stage, rather than being silently removed. -/
theorem split_filtered_prefix (L : List α) (p : α→Bool) (A B : List α)
    (h : L.filter p=A++B) :
    ∃ before after,L=before++after ∧ before.filter p=A ∧ after.filter p=B := by
  induction L generalizing A with
  | nil =>
    have a : A=[] := by cases A <;> simp_all
    have b : B=[] := by simp [a] at h; exact h
    exact ⟨[],[],rfl,a.symm,b.symm⟩
  | cons x L ih =>
    cases A with
    | nil => exact ⟨[],x::L,rfl,rfl,h⟩
    | cons a A =>
      by_cases sel : p x=true
      · have eq : x=a ∧ L.filter p=A++B := by simpa [List.filter_cons,sel] using h
        obtain ⟨before,after,pre,good,remain⟩ := ih A eq.2
        refine ⟨x::before,after,congrArg (List.cons x) pre,?_,remain⟩
        rw [List.filter_cons,sel,ite_eq_left rfl,good,eq.1]
      · have e : L.filter p=(a::A)++B := by simpa [sel] using h
        obtain ⟨before,after,pre,good,remain⟩ := ih (a::A) e
        exact ⟨x::before,after,congrArg (List.cons x) pre,by simp [sel,good],remain⟩

variable {T : Tree}
def spreadMoves (trace : List (Fin T.order)) (marker : Fin T.order→Bool) :
    List (CoreMove T.order) := trace.map fun x => (x,marker x)

theorem spread_move_sites (trace : List (Fin T.order)) (marker : Fin T.order→Bool) :
    (spreadMoves trace marker).map Prod.fst=trace := by
  simp [spreadMoves,List.map_map,Function.comp_def]

theorem spread_sample_sites (trace : List (Fin T.order)) (marker : Fin T.order→Bool) :
    sampled (spreadMoves trace marker)=trace.filter marker := by
  simp [spreadMoves,sampled,List.filter_map,List.map_map,Function.comp_def]

def empty_spread_start (T : Tree) (H : Graph w) (q : Fin w) : PartialEmbedding T.graph H [] where
  image := fun _ => q
  injectiveOn := by simp
  adjacent := by simp

structure SampleCore (T : Tree) (E : List (Edge w)) (sample : List (Fin T.order)) (Q W qBan wBan : List (Fin w))
    (floor : Nat) (fixedImage : Fin w) (trace : List (Fin T.order)) (tag : Fin T.order→Bool) where
  exactRoster : trace.filter tag=sample
  R : CoreRun T (debitForest (Edge.graphComplete w) E) []
      (empty_spread_start T _ fixedImage) (spreadMoves trace tag)
  stock : R.localStock Q floor
  book : R.addresses Q W qBan wBan

/-- Select exactly the true original lead ending at a prescribed
filtered sample lead, then physically place it with actual earlier
edge and charge accounts. Every reached path preserves earlier
donor parent placements. -/
theorem make_spread_sample (T : Tree) (root : Fin T.order) (E : List (Edge w))
    (whole : List (Fin T.order)) (tag : Fin T.order→Bool) (sample later : List (Fin T.order))
    (cut : whole.filter tag=sample++later)
    (nd : whole.Nodup)
    (order : whole.Pairwise (fun a b => T.graph.depth root a≤T.graph.depth root b))
    (ind : ∀ x,tag x=true→∀ y,tag y=true→¬T.graph.Adj x y)
    (Q W qBan wBan : List (Fin w)) (floor cLoss dLoss : Nat) (fixed : Fin w)
    (room : Room Q W qBan wBan floor sample.length whole.length 0 cLoss dLoss 0)
    (positive : 0<floor)
    (toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto E W y).length≤dLoss) :
    ∃ lead rest,whole=lead++rest ∧ rest.filter tag=later ∧
      Nonempty (SampleCore T E sample Q W qBan wBan floor fixed lead tag) := by
  obtain ⟨lead,rest,h,eq,last⟩ := split_filtered_prefix whole tag sample later cut
  have pnd := (List.nodup_append.mp (h ▸ nd)).1
  have po := (List.pairwise_append.mp (h ▸ order)).1
  have count : lead.length≤whole.length := by rw [h,List.length_append]; omega
  let start := empty_spread_start T (debitForest (Edge.graphComplete w) E) fixed
  obtain ⟨R,stock,book⟩ := build_actual_run room tag root start (spreadMoves lead tag)
    (by intro a h; obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; rfl)
    (by rw [spread_move_sites]; exact pnd)
    (by rw [spread_move_sites]; exact po)
    (by simpa [spreadMoves] using count)
    (by rw [spread_sample_sites,eq]; exact Nat.le_refl _)
    positive (by simp) ind toQ toW QW (by simp)
  exact ⟨lead,rest,h,last,⟨⟨eq,R,stock,book⟩⟩⟩

end BHPT.SmallCore.ExceptionalSpread
