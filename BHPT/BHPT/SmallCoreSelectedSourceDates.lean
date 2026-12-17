module
public import BHPT.SmallCoreSelectedSourceSupport

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted DiffuseOwner

/-- A selected original source at a concrete date. The unpaid fan
claim remains true after later insertions consisting only of core
vertices. This does not permit any independently chosen old frame. -/
structure DatedSource {T : Tree} {n b K q : Nat} (U : EligibleSource T n b K q) (m : Nat)
    (H : Graph w) (live : List (Fin T.order)) (f : PartialEmbedding T.graph H live) where
  selected : List (Fin T.order)
  source : selected⊆U.roster
  distinct : selected.Nodup
  lower : 10000*m≤mass selected (tipCount T)
  upper : mass selected (tipCount T)≤10000*m+q
  notPlaced : ∀ u∈selected,u∉live
  untouched : ∀ u∈selected,∀ t∈withheldLeaves T.graph u,t∉live

namespace DatedSource
variable {T : Tree} {n b K q m w : Nat} {U : EligibleSource T n b K q}
    {H : Graph w} {live : List (Fin T.order)} {f : PartialEmbedding T.graph H live}
    (S : DatedSource U m H live f)

theorem no_paid_tip_after_core_only (now : List (Fin T.order))
    (stock : ∀ t∈now,t∈live ∨ t∈T.coreLabels) :
    ∀ u∈S.selected,∀ t∈withheldLeaves T.graph u,t∉now := by
  intro u us tip birth seen
  rcases stock tip seen with was|hc
  · exact S.untouched u us tip birth was
  · have d := (withheld_degree _ _ _ birth).1
    have c := (T.mem_coreLabels tip).mp hc
    omega

/-- Actual original core extension order from this state. An unplaced
selected original site occurs in this literal suffix. -/
theorem source_in_ordered_suffix :
    let R := orderedForest T U.root (Hall.without T.coreLabels live)
    S.selected⊆R ∧
      R.Pairwise (fun a b=>T.graph.depth U.root a≤T.graph.depth U.root b) := by
  dsimp only
  refine ⟨?_,orderedForest_ordered _ _ _⟩
  intro u us
  exact (orderedForest_perm _ _ _).mem_iff.mpr
    (Hall.mem_without.mpr ⟨U.core (S.source us),S.notPlaced u us⟩)

end DatedSource

theorem LargeAssistedSource.dated {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
    (X : LargeAssistedSource U p m) {H : Graph w}
    (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps)) :
    ∃ S : DatedSource U m H (finalLive X.fixed X.steps) f,S.selected=X.selected := by
  have nd : (X.fixed++(X.main.centers++X.selected)).Nodup := X.distinct
  refine ⟨⟨X.selected,?_,(List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1,
    X.selectedWeight.1,X.selectedWeight.2,X.selected_remain_unplaced,?_⟩,rfl⟩
  · intro u um
    apply X.source
    exact (show u∈X.fixed++(X.main.centers++X.selected) from
      List.mem_append_right _ (List.mem_append_right _ um))
  · exact all_selected_tips_unspent T X.selected [] _
      (fun _ _ => List.not_mem_nil) (fun _ hm => .inl (X.prior_only_core hm))

end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)

/-- Select the already executed single receipt by its original guest
name, keeping both the literal star and its selected roster. -/
theorem SingleHistory.dated_source {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory M L E) {x : Fin (m+1+p)} (hx : x∈L) (hU : x∈U) :
    ∃ P : PeelStar (A x) x Z.exceptionPassive,
    ∃ S' : DatedSource (M.original x hU) U.length _ (P.root::P.tips) P.embed,
      P.paid⊆E ∧ P.root∈(M.original x hU).roster ∧ P.root∉S'.selected := by
  induction S with
  | nil => exact False.elim (List.not_mem_nil hx)
  | @add y L E ys s kept root inU nd separate lower upper next ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst y
      have core : s.root∈(A x).coreLabels := (M.original x hU).core root
      have old : ∀ t∈s.root::s.tips,t∈(A x).coreLabels ∨
          ∃ v∈[s.root],t∈withheldLeaves (A x).graph v := by
        intro t h
        rcases List.mem_cons.mp h with rfl|hm
        · exact .inl core
        · exact .inr ⟨s.root,List.mem_cons_self,s.original hm⟩
      refine ⟨s,⟨kept,inU,nd,lower,upper,?_,?_⟩,fun _ h=>List.mem_append_left _ h,root,separate⟩
      · intro u um uf
        rcases List.mem_cons.mp uf with rfl|leaf
        · exact separate um
        · have du := (withheld_degree _ _ _ (s.original leaf)).1
          have cu := ((A x).mem_coreLabels u).mp ((M.original x hU).core (inU um))
          omega
      · exact all_selected_tips_unspent (A x) kept [s.root] _
          (fun _ hu same=>separate ((List.eq_of_mem_singleton same) ▸ hu)) old
    · obtain ⟨P,S',within,root,stay⟩ := ih h
      exact ⟨P,S',fun _ h=>List.mem_append_right _ (within h),root,stay⟩

end BHPT.SmallCore.Regular.Layout
