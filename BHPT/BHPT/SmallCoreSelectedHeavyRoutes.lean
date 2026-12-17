module
public import BHPT.SmallCoreSelectedHeavyPrefix
public import BHPT.SmallCoreExceptionalSpreadTimeline

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted ExceptionalSelected
variable {T : Tree} {w : Nat} {root : Fin T.order}
    {sample extra sel : List (Fin T.order)} (S : SpreadTimeline T root sample extra sel)
variable {H : Graph w}

/-- Same already-paid spread prefix, normalized as old donor
ancestors and fixed auxiliary cores. The selected phase keeps the
actual third sweep, including its tie-depth partition. -/
def SpreadTimeline.heavy_date
    (f : PartialEmbedding T.graph H
      (finalLive (finalLive [] (spreadMoves S.lead (fun u=>decide (u∈sample++extra))))
        (spreadMoves S.middle (fun u=>decide (u∈sample++extra)))))
    (selectedND : (sample++extra++sel).Nodup)
    (independent : ∀ u∈sample++extra++sel,∀ v∈sample++extra++sel,¬T.graph.Adj u v) :
    HeavyOriginalDate T H _ f := by
  let initialNames := S.lead++S.middle
  let aux := sample++extra
  let donors := Hall.without initialNames aux
  have eq : (finalLive (finalLive [] (spreadMoves S.lead (fun u=>decide (u∈sample++extra))))
        (spreadMoves S.middle (fun u=>decide (u∈sample++extra)))).Perm initialNames := by
    unfold finalLive
    simp only [List.append_nil,List.map_reverse,spread_move_sites]
    exact (((List.reverse_perm _).append (List.reverse_perm _))).trans List.perm_append_comm
  have auxList : ∀ u∈aux,u∈initialNames := by
    intro u uAux
    rcases List.mem_append.mp uAux with uS|uE
    · exact List.mem_append_left _ (List.mem_filter.mp (S.sampleExact.mem_iff.mpr uS)).1
    · exact List.mem_append_right _ (List.mem_filter.mp (S.auxExact.mem_iff.mpr uE)).1
  have preND := (List.nodup_append.mp (S.core.nodup_iff.mpr ((List.nodup_finRange _).filter _))).1
  have split : (donors++aux).Perm initialNames := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨preND.filter _,(List.nodup_append.mp selectedND).1,
        fun _ hm _ h eq=>(Hall.mem_without.mp hm).2 (eq.symm ▸ h)⟩) preND).mpr
    intro u
    rw [List.mem_append]
    change (u∈donors ∨ u∈aux)↔u∈initialNames
    rw [show u∈donors↔u∈initialNames ∧ u∉aux from Hall.mem_without]
    constructor
    · exact fun e=>e.elim And.left (auxList u)
    · intro h
      by_cases e : u∈aux
      · exact .inr e
      · exact .inl ⟨h,e⟩
  exact ⟨root,aux,donors,S.rest,sel,split.trans eq.symm,
    (split.append_right _).trans S.core,S.selectedLater,
    List.perm_append_comm.nodup_iff.mpr selectedND,
    (fun u um v vm=>independent u (List.perm_append_comm.mem_iff.mp um)
      v (List.perm_append_comm.mem_iff.mp vm)),
    (List.pairwise_append.mp S.order).2.1,
    (fun u um v vm=>(List.pairwise_append.mp S.order).2.2 u (Hall.mem_without.mp um).1 v vm)⟩

end BHPT.SmallCore.ExceptionalSpread

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)

theorem SingleHistory.heavy_source {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory M L E) {x : Fin (m+1+p)} (hL : L⊆M.labelList .single) (hx : x∈L) :
    ∃ P : PeelStar (A x) x Z.exceptionPassive,
    ∃ A₀ : SelectedFront (A x) (m+1+p),
      P.paid⊆E ∧ A₀.fixed=[P.root] ∧ A₀.image P.root=P.embed.image P.root ∧
      A₀.selected⊆(M.original x ((M.in_group x .single).mp (hL hx)).1).roster ∧
      10000*U.length≤mass A₀.selected (tipCount (A x)) ∧
      mass A₀.selected (tipCount (A x))≤10000*U.length+q := by
  obtain ⟨P,S',paid,source,non⟩ := SingleHistory.dated_source Z M S hx ((M.in_group x .single).mp (hL hx)).1
  let A₀ := M.single_front (hL hx) P S'.selected source S'.source S'.distinct non
  exact ⟨P,A₀,paid,rfl,rfl,S'.source,S'.lower,S'.upper⟩

/-- No unassigned non-single guest is allowed to fall into a new
source case. In particular, empty spread groups are vacuous and a
subcritical cyclic group is routed to its actual assisted job. -/
theorem native_auxiliary_route {x : Fin (m+1+p)} (hx : x∈U) :
    x∈M.labelList .single ∨
    (x∈M.labelList .cyclic ∧ J≤(M.labelList .cyclic).length) ∨
    (x∈M.labelList .spread ∧ p≤20*(M.labelList .spread).length) ∨
    x∈M.assisted := by
  unfold AuxMenu.assisted
  cases kind : M.kind x with
  | single => exact .inl ((M.in_group x .single).mpr ⟨hx,kind⟩)
  | cyclic =>
    have h := (M.in_group x .cyclic).mpr ⟨hx,kind⟩
    by_cases small : (M.labelList .cyclic).length<J
    · exact .inr (.inr (.inr (List.mem_append_left _ (by simpa only [ite_eq_left small] using h))))
    · exact .inr (.inl ⟨h,Nat.le_of_not_gt small⟩)
  | spread =>
    have h := (M.in_group x .spread).mpr ⟨hx,kind⟩
    by_cases small : 20*(M.labelList .spread).length<p
    · exact .inr (.inr (.inr (List.mem_append_right _ (by simpa only [ite_eq_left small] using h))))
    · exact .inr (.inr (.inl ⟨h,Nat.le_of_not_gt small⟩))

end BHPT.SmallCore.Regular.Layout
