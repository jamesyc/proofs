module
public import BHPT.SmallCoreSelectedInputFamily
public import BHPT.SmallCoreSelectedAuxRestore

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.NativeSelectedInput
open Assisted MultiLeaf DiffuseOwner
variable {T : Tree} {w n b K q m : Nat} {U : EligibleSource T n b K q} {H J : Graph w}
  (S : NativeSelectedInput (m:=m) U H)
  {new : List (Fin T.order)} (core : PartialEmbedding T.graph J new)
  (perm : new.Perm T.coreLabels) (keep : ∀ u∈S.old,core.image u=S.core.image u)
  {P : List (Fin w)} (tipHeads : ∀ u∈S.earlier.tips,S.earlier.paidAt.image u∈P)
  (fresh : ∀ u∈new,u∉S.old→core.image u∉P)

theorem original_core_subset : S.old⊆T.coreLabels :=
  fun _ h=>S.date.allCore.mem_iff.mp (List.mem_append_left _ (S.date.oldNames.mem_iff.mpr h))

include keep tipHeads fresh in
theorem tip_heads_distinct_from_new_core (u : Fin T.order) (ut : u∈S.earlier.tips) :
    S.earlier.paidAt.image u∉new.map core.image := by
  intro seen
  obtain ⟨y,yn,eq⟩ := List.mem_map.mp seen
  by_cases old : y∈S.old
  · have e := (S.earlier.preserved y old).trans ((keep y old).symm.trans eq)
    have same := S.earlier.paidAt.injectiveOn (List.mem_append_left _ old)
      (List.mem_append_right _ ut) e
    exact S.earlier.new u ut (same ▸ old)
  · exact fresh y yn old (eq.symm ▸ tipHeads u ut)

noncomputable def original_frame (large : 2≤T.size) : Frame T (Edge.graphComplete w) :=
  Frame.from_full_core
    (S.earlier.with_core core perm.subset (S.tip_heads_distinct_from_new_core core keep tipHeads fresh))
    large (fun _ h=>List.mem_append_left _ (perm.symm.subset h))

theorem original_frame_live (large : 2≤T.size) :
    (S.original_frame core perm keep tipHeads fresh large).live=new++S.earlier.tips := rfl

theorem original_frame_image (large : 2≤T.size) (u : Fin T.order) (h : u∈new) :
    (S.original_frame core perm keep tipHeads fresh large).placed.image u=core.image u :=
  S.earlier.with_core_image core perm.subset (S.tip_heads_distinct_from_new_core core keep tipHeads fresh) u h

theorem original_frame_tip_image (large : 2≤T.size) (u : Fin T.order) (h : u∈S.earlier.tips) :
    (S.original_frame core perm keep tipHeads fresh large).placed.image u=S.earlier.paidAt.image u :=
  S.earlier.with_core_tip core perm.subset (S.tip_heads_distinct_from_new_core core keep tipHeads fresh) u h

theorem original_frame_bill (large : 2≤T.size) :
    (core.payment (fun _=>true)++S.earlier.bill).Perm
      ((S.original_frame core perm keep tipHeads fresh large).placed.payment (fun _=>true)) :=
  S.earlier.with_core_whole_payment core
    (fun _ h=>perm.symm.subset (S.original_core_subset h)) perm.subset keep (S.tip_heads_distinct_from_new_core core keep tipHeads fresh)

theorem original_frame_selected_unspent (large : 2≤T.size) :
    ∀ u∈S.date.selected,∀ t∈withheldLeaves T.graph u,
      t∉(S.original_frame core perm keep tipHeads fresh large).live :=
  S.keep_selected_fans _ (fun _ h=>(List.mem_append.mp h).elim
    (fun hm=>.inr (perm.subset hm)) (fun hm=>.inl (List.mem_append_right _ hm)))

end BHPT.SmallCore.ExceptionalSelected.NativeSelectedInput
