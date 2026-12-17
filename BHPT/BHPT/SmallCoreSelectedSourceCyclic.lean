module
public import BHPT.SmallCoreSelectedSourceDates
public import BHPT.SmallCoreExceptionalCyclicNative

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalCyclic DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)
variable {E : List (Edge (m+1+p))} {jp : 0<J}

theorem CyclicMenuReceipt.dated_source (C : Z.CyclicMenuReceipt M E jp)
    (i : Fin (cyclicSize M)) (hi : cyclicAddress M i∈U) :
    ∃ S : DatedSource (M.original (cyclicAddress M i) hi) U.length _
      ((C.seeds i).fixed++(List.finRange p).map (C.cut.guest i).leaf) (C.cut.guest i).out,
      S.selected=(C.seeds i).selected := by
  let T := A (cyclicAddress M i)
  let W := M.original (cyclicAddress M i) hi
  let P := C.seeds i
  let C' := C.cut.guest i
  let live := P.fixed++(List.finRange p).map C'.leaf
  have siteFixed (j : Fin J) : C.site i j∈P.fixed := by
    change C.site i j∈(C.seeds i).fixed
    rw [C.listed]
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have disjointSlots (u : Fin T.order) (us : u∈P.selected) : u∉P.fixed :=
    fun h=>(List.nodup_append.mp P.nd).2.2 _ h _ us rfl
  have old : ∀ u∈live,u∈T.coreLabels ∨ ∃ v∈P.fixed,u∈withheldLeaves T.graph v := by
    intro u hu
    rcases List.mem_append.mp hu with pre|new
    · exact .inl (P.each (List.mem_append_left _ pre))
    · obtain ⟨h,_,rfl⟩ := List.mem_map.mp new
      exact .inr ⟨C.site i (phase jp h),siteFixed _,C'.parent h⟩
  refine ⟨⟨P.selected,fun _ h=>C.source i hi (List.mem_append_right _ h),
    (List.nodup_append.mp P.nd).2.1,C.lower i,C.upper i,?_,
    all_selected_tips_unspent T P.selected P.fixed live disjointSlots old⟩,rfl⟩
  intro u us upl
  rcases List.mem_append.mp upl with uf|tip
  · exact disjointSlots u us uf
  · obtain ⟨h,_,rfl⟩ := List.mem_map.mp tip
    have d := (withheld_degree _ _ _ (C'.parent h)).1
    have c := (T.mem_coreLabels (C'.leaf h)).mp (P.each (List.mem_append_right _ us))
    change 2≤T.graph.degree (C'.leaf h) at c
    change T.graph.degree (C'.leaf h)=1 at d
    omega

end BHPT.SmallCore.Regular.Layout
