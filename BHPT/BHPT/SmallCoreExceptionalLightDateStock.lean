module
public import BHPT.SmallCoreExceptionalLightDateMeans

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
variable {T : Tree} {H : Graph w} {L : List (Fin T.order)}

theorem siteBook_injective (f : PartialEmbedding T.graph H L) (sel aux : List (Fin T.order)) (nd : L.Nodup) :
    ((siteBook f sel aux).map Prod.fst).Nodup := by
  unfold siteBook
  rw [List.map_map]
  apply List.pairwise_map.mpr
  exact (nd.filter _).imp_of_mem (fun ha hb ne eq=>ne
    (f.injectiveOn (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 eq))

end BHPT.SmallCore.ExceptionalSelected.Light

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
open Assisted DiffuseOwner ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
  {Q W qBan wBan : List (Fin (m+1+p))}
  {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

/-- A single emitted event is an actual named original source and
carries its own earlier eligible menu. -/
theorem event_original (a : NamedEvent T (m+1+p)) (am : a∈B.original.events) :
    ∃ e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p),∃ k : {x // x∈e.keys},
      ∃ _S : NativeEntry e Q qBan J.cell (333*Q.length/1000) J.originalSelected J.originalAux J.fullLive
        B.original.last.frame,
      a.source∈J.originalSelected ∧ e.event k=a := by
  let tape := C.rawTape
  have paid := tape.entered_and_paid B.original.draws B.original.events B.original.last B.original.read
  obtain ⟨e,em,k,eq⟩ := paid.mem_event a am
  have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have oldND := (List.nodup_append.mp nd).2.1
  obtain ⟨⟨S⟩,u,h,same⟩ := ExceptionalSelected.Light.CoreRun.entered_original
    C.walk J.originalSelected J.originalAux Q qBan J.cell (333*Q.length/1000)
    C.exactCells C.localStock oldND B.original.draws B.original.events B.original.last B.original.read e em
  exact ⟨e,k,S,(eq ▸ (same k).symm) ▸ (J.selectedExact ▸ h),eq⟩

theorem event_exact_weight (a : NamedEvent T (m+1+p)) (aMem : a∈B.original.events) :
    a.weight=tipCount T a.source := by
  obtain ⟨e,k,S,_,eq⟩ := B.event_original Z a aMem
  rw [←eq,S.row k]

theorem event_stock :
    mass B.original.events NamedEvent.weight=mass J.originalSelected (tipCount T) := by
  have s := (ExceptionalSelected.Light.CoreRun.lightTape_centers J.originalSelected J.originalAux
    C.walk B.original.draws B.original.events B.original.last B.original.read).1
  have s := s.trans J.selectedExact
  unfold mass
  rw [←s,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun a h=>B.event_exact_weight Z a h))

theorem event_count : B.original.events.length=J.originalSelected.length := by
  have s := (ExceptionalSelected.Light.CoreRun.lightTape_centers J.originalSelected J.originalAux
    C.walk B.original.draws B.original.events B.original.last B.original.read).1
  have s := s.trans J.selectedExact
  simpa only [List.length_map] using congrArg List.length s

theorem original_jump_range (limit : Nat) (top : ∀ u∈J.originalSelected,tipCount T u≤limit)
    (a : NamedEvent T (m+1+p)) (aMem : a∈B.original.events) :
    a.weight≤limit ∧ ∀ x y,increment a.before x y a.label a.weight≤limit := by
  obtain ⟨e,k,S,h,eq⟩ := B.event_original Z a aMem
  have source : S.source=a.source := by rw [←eq,S.row k]
  rw [←source] at h
  rw [←eq,S.row k]
  refine ⟨top _ h,fun x y => increment_cap _ _ _ _ _ _ (top _ h) ?_⟩
  apply load_single _ x limit (siteBook_injective S.placed J.originalSelected J.originalAux S.nd)
  intro row rm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp rm
  change (if u∈J.originalSelected then tipCount T u else 0)≤limit
  split
  · exact top _ (by assumption)
  · exact Nat.zero_le _

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
