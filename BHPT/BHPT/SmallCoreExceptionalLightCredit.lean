module
public import BHPT.SmallCoreExceptionalLightDated
public import BHPT.SmallCoreExceptionalHeavyDebitCredit

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
open Assisted DiffuseOwner ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
    {Q W qBan wBan : List (Fin (m+1+p))}
    {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (L : C.Payment)

private theorem newLive (u : Fin T.order) (hu : u∈J.todo.map Prod.fst) : u∈J.fullLive := by
  apply List.mem_append_left
  simpa only [List.map_reverse,List.mem_reverse] using hu

def newOriginal : PartialEmbedding T.graph (J.seed.ownResidual (Z.internalDebits++E)) (J.todo.map Prod.fst) where
  image := L.original.last.frame.image
  injectiveOn := fun u v h=>L.original.last.frame.injectiveOn (newLive Z _ u) (newLive Z _ v) h
  adjacent := fun u v h=>L.original.last.frame.adjacent (newLive Z _ u) (newLive Z _ v) h

noncomputable def meterDelta :=
  DonorMeters.originalDonors (newOriginal Z L) W J.root J.originalSelected J.originalAux []

noncomputable def nextMeter (old : DonorMeters (m+1+p)) := (meterDelta Z L).append old

theorem meter_caps (old : DonorMeters (m+1+p)) {s passive K factor : Nat}
    (before : old.Caps s passive) (scheduled : old.ban s passive⊆wBan)
    (off : ∀ y∈W,y∉Q)
    (heavyEnough : ∀ u∈J.originalSelected++J.originalAux,K≤tipCount T u)
    (total : mass (J.originalSelected++J.originalAux) (tipCount T)≤factor*s)
    (tiny : 10000000000*factor≤K) (k0 : 0<K)
    (stock : mass J.originalSelected (tipCount T)≤10009*s) :
    (nextMeter Z L old).Caps s passive := by
  have names : (J.todo.map Prod.fst).Nodup := by
    have all := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
    change (J.todo.reverse.map Prod.fst++J.old).Nodup at all
    have h := (List.nodup_append.mp all).1
    rw [List.map_reverse] at h
    exact (List.reverse_perm _).nodup_iff.mp h
  apply DonorMeters.record_original_with_roster old (newOriginal Z L) W _ _ _
    (spread:=[]) names before (List.nodup_append.mp J.marked).1 List.nodup_nil heavyEnough total tiny k0 stock
    (by simp [mass])
  intro u um uw hb
  change L.original.last.frame.image u∈W at uw
  change L.original.last.frame.image u∈old.ban s passive at hb
  rcases (roster_split J.todo u).mp um with sm|dm
  · exact off _ uw (L.centers u (J.selectedExact ▸ sm)).1
  · exact (L.donors u dm).2 (scheduled hb)

noncomputable def creditAfter (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) : DonorMeters.PhysicalCreditRow Q where
  tree := T
  host := J.seed.ownResidual (Z.internalDebits++E)
  live := J.fullLive
  map := L.original.last.frame
  core := fun _ h=>J.fullCore.mem_iff.mp h
  roster := J.originalSelected++J.originalAux
  visible := by
    intro u um uq
    rcases List.mem_append.mp um with new|old
    · have appear : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using new
      rcases (roster_split J.todo u).mp appear with s|d
      · exact List.mem_append_left _ (J.selectedExact ▸ s)
      · exact False.elim (off _ (L.donors u d).1 uq)
    · exact List.mem_append_right _ (oldQ u old (L.original.last.kept u old ▸ uq))

theorem credit_debit_perm (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux) (off : ∀ x∈W,x∉Q) :
    ((HeavyDatedJob.Receipt.creditBefore Z (J:=J) oldQ).debit++
      L.original.last.frame.payment (PartialEmbedding.resumeOwner J.old)).Perm
      (creditAfter Z L oldQ off).debit :=
  PartialEmbedding.payment_append_native J.seed L.original.last.frame (J.oldInFull Z) L.original.last.kept

theorem credit_charge_perm (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux) (off : ∀ x∈W,x∉Q) :
    ((creditAfter Z L oldQ off).charges W).Perm
      ((meterDelta Z L).incidences++(HeavyDatedJob.Receipt.creditBefore Z (J:=J) oldQ).charges W) := by
  have all : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
    change (J.todo.reverse.map Prod.fst++J.old).Perm _
    exact ((List.reverse_perm _).map _).append_right _
  exact DonorMeters.prepay_original_append L.original.last.frame J.seed (newOriginal Z L) W _
    all L.original.last.kept (fun _ _=>rfl)

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
