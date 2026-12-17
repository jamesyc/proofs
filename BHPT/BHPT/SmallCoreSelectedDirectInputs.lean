module
public import BHPT.SmallCoreSelectedNativeInputs
public import BHPT.SmallCoreSelectedVisibleAux

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
open Assisted DiffuseOwner
variable {T : Tree} {w : Nat} {x : Fin w} {heads : List (Fin w)}
    (S : PeelStar T x heads)

def peelCore : PartialEmbedding T.graph (Edge.graphComplete w) [S.root] :=
  ⟨S.embed.image,
   (fun hu hv e=>S.embed.injectiveOn (List.mem_append_left _ hu) (List.mem_append_left _ hv) e),
   (fun hu hv e=>S.embed.adjacent (List.mem_append_left _ hu) (List.mem_append_left _ hv) e)⟩

theorem single_suffix_all :
    S.embed.payment (PartialEmbedding.resumeOwner [S.root])=S.embed.payment (fun _=>true) := by
  have on (e : Edge T.order) : PartialEmbedding.resumeOwner [S.root] e=true := by
    simp only [PartialEmbedding.resumeOwner,Bool.not_eq_true',decide_eq_false_iff_not,List.mem_singleton]
    exact fun both=>e.low_ne_high (both.1.trans both.2.symm)
  rw [show PartialEmbedding.resumeOwner [S.root]=(fun _=>true) from funext on]

def of_single (apart : x∉heads) : AuxSnapshot (peelCore S) where
  tips := S.tips
  paidAt := S.embed
  preserved := fun _ _=>rfl
  tipND := S.tipsNodup
  leaves := fun u h=>⟨S.root,List.mem_cons_self,S.original h⟩
  new := fun u h core=> T.graph.adj_irrefl S.root ((List.eq_of_mem_singleton core) ▸
    (withheld_degree _ _ _ (S.original h)).2)
  bill := S.paid
  billExact := by rw [single_suffix_all S]; exact S.original_edges_exact apart

end BHPT.SmallCore.ExceptionalSelected.AuxSnapshot

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)

theorem SingleHistory.native_selected_input {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory M L E) {x : Fin (m+1+p)} (hL : L⊆M.labelList .single)
    (hx : x∈L) (hU : x∈U) (apart : x∉Z.exceptionPassive) :
    ∃ P : NativeSelectedInput (m:=U.length) (M.original x hU) Z.hostGraph,
      P.earlier.bill⊆E ∧
      (∀ u∈P.earlier.tips,P.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈P.date.aux,P.core.image u=x) ∧ P.date.donors=[] ∧ P.date.VisibleAux 1 := by
  obtain ⟨P,S',invoice,source,non⟩ := SingleHistory.dated_source Z M S hx hU
  let front := M.single_front (hL hx) P S'.selected source S'.source S'.distinct non
  let f : PartialEmbedding (A x).graph Z.hostGraph front.fixed := front.seed _
  let date := front.original_date Z.hostGraph
  let snap : AuxSnapshot f := (AuxSnapshot.of_single P apart)
  have spend : ∀ t∈snap.tips,∃ u∈date.aux,t∈withheldLeaves (A x).graph u :=
    fun t h=>⟨P.root,List.mem_cons_self,P.original h⟩
  have support : (date.selected++date.aux)⊆(M.original x hU).roster := by
    intro u um
    rcases List.mem_append.mp um with a|b
    · exact S'.source a
    · exact (List.eq_of_mem_singleton b).symm ▸ source
  refine ⟨⟨front.fixed,f,date,snap,spend,support,S'.lower,S'.upper⟩,invoice,?_,?_,rfl,date.visible_aux_of_small 1 (Nat.le_refl _)⟩
  · exact fun _ hu=>P.tip_image _ hu
  · intro u hu
    have eq : u=P.root := List.eq_of_mem_singleton hu
    exact eq.symm ▸ P.placed

theorem CyclicMenuReceipt.native_selected_input {E : List (Edge (m+1+p))} {jp : 0<J}
    (C : Z.CyclicMenuReceipt M E jp) (i : Fin (cyclicSize M)) (hU : cyclicAddress M i∈U) :
    ∃ P : NativeSelectedInput (m:=U.length) (M.original (cyclicAddress M i) hU) Z.hostGraph,
      P.earlier.bill=(C.cut.guest i).paid ∧
      (∀ u∈P.earlier.tips,P.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      P.date.donors=[] ∧ P.date.VisibleAux J := by
  let front := C.seeds i
  let date := front.original_date Z.hostGraph
  have live (j : Fin J) : C.site i j∈front.fixed := by
    change C.site i j∈(C.seeds i).fixed
    rw [C.listed]
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  let snap : AuxSnapshot (front.seed Z.hostGraph) := AuxSnapshot.of_cyclic (C.cut.guest i) live
  have support : (date.selected++date.aux)⊆(M.original (cyclicAddress M i) hU).roster :=
    fun _ h=>C.source i hU (List.perm_append_comm.mem_iff.mp h)
  refine ⟨⟨front.fixed,front.seed _,date,snap,snap.leaves,support,C.lower i,C.upper i⟩,rfl,?_,rfl,date.visible_aux_of_small J ?_⟩
  · exact AuxSnapshot.of_cyclic_tip_host (C.cut.guest i) live Z.cyclicHead_mem
  · change (C.seeds i).fixed.length≤J
    rw [C.listed,List.length_map,List.length_finRange]
    exact Nat.le_refl _

end BHPT.SmallCore.Regular.Layout
