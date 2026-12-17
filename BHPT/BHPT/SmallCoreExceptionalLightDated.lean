module
public import BHPT.SmallCoreExceptionalHeavyFamily
public import BHPT.SmallCoreNativeTipReplay
public import BHPT.SmallCoreExceptionalLightAddresses
public import BHPT.SmallCoreExceptionalLightCellWalk
public import BHPT.SmallCoreExceptionalLightReceipt

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

namespace HeavyDatedJob
variable {T : Tree} (J : Z.HeavyDatedJob T)

/-- A light date uses the same original frame format as a heavy date,
but no old-pair rule. Each walk is rooted in the current real debit. -/
structure LightChoice (E : List (Edge (m+1+p))) (Q W qBan wBan : List (Fin (m+1+p))) where
  walk : CoreRun T (J.seed.ownResidual (Z.internalDebits++E)) J.old
    (J.seed.reopenOwn (Z.internalDebits++E)) J.todo
  physical : walk.addresses Q W qBan wBan
  palette : Q++W⊆Z.outerLabels
  oldSafe : ∀ u∈J.old,J.seed.image u∈Z.outerLabels
  localStock : walk.localStock Q (333*Q.length/1000)
  namedCells : inCells J.cell walk
  exactCells : cellExact Q qBan J.cell walk

namespace LightChoice
variable {J} {E : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))} (C : J.LightChoice Z E Q W qBan wBan)

noncomputable def rawTape :
    Tape (NamedEvent T (m+1+p)) (Placed (J.seed.reopenOwn (Z.internalDebits++E)) J.todo)
      (m+1+p) (sampled J.todo).length :=
  Light.CoreRun.lightTape J.originalSelected J.originalAux C.walk

/-- The actual finite outcome includes the exact original resumed
frame and the resulting physical history. The tip invoice only
adds new original core vertices. -/
structure Payment where
  original : C.rawTape.Receipt
  after : List (Edge (m+1+p))
  march : Z.EarlyRun Z.hostGraph Z.internalDebits after
  paid : after.Perm (E++original.last.frame.payment (PartialEmbedding.resumeOwner J.old))
  centers : ∀ x∈J.originalSelected,original.last.frame.image x∈Q ∧ original.last.frame.image x∉qBan
  donors : ∀ x∈donorSites J.todo,original.last.frame.image x∈W ∧ original.last.frame.image x∉wBan

namespace Payment
variable {C} (pay : C.Payment)
include W

noncomputable def newTips := tipDelta pay.original.last.frame W J.old

theorem paid_tips (b : Nat) (T0 : 2≤T.size)
    (h : T.size≤b) : mass pay.newTips Prod.snd≤b :=
  Nat.le_trans (tip_delta_room _ _ T0) h

theorem exact_tips :
    (pay.newTips++tipChargeOn J.seed W).Perm (tipChargeOn pay.original.last.frame W) :=
  tip_delta_split J.seed pay.original.last.frame W J.oldInFull pay.original.last.kept

theorem next_tip_cap (bill : List (Fin (m+1+p)×Nat)) (τ bump : Nat)
    (prior : ∀ y,forestLoad bill y≤τ+bump)
    (good : ∀ u∈T.coreLabels,tipCount T u≤bump)
    (sep : ∀ y∈W,y∉Q) (guard : busyForest bill τ⊆wBan) :
    ∀ y,forestLoad (pay.newTips++bill) y≤τ+bump := by
  apply tip_delta_cap _ _ _ _ _ prior (fun u hu _ _ => good u hu)
  intro u _ h noOld atW blocked
  have occurred : u∈J.todo.map Prod.fst := by
    have a := (List.mem_append.mp h).resolve_right noOld
    simpa only [List.map_reverse,List.mem_reverse] using a
  rcases (roster_split J.todo u).mp occurred with draw|donor
  · exact sep _ atW (pay.centers u (J.selectedExact ▸ draw)).1
  · exact (pay.donors u donor).2 (guard blocked)

end Payment

include Q W qBan wBan in
theorem pay_native (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (seen : C.rawTape.Receipt) :
    ∃ pay : C.Payment,pay.original=seen := by
  have geo := read_addresses C.walk J.originalSelected J.originalAux Q W qBan wBan C.physical
    seen.draws seen.events seen.last seen.read
  have inside (u : Fin T.order) (um : u∈J.fullLive) : seen.last.frame.image u∈Z.outerLabels := by
    rcases List.mem_append.mp um with hm|hm
    · have appears : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using hm
      exact ((roster_split J.todo u).mp appears).elim
        (fun h=>C.palette (List.mem_append_left _ (geo.1 u h).1))
        (fun h=>C.palette (List.mem_append_right _ (geo.2 u h).1))
    · exact (seen.last.kept u hm).symm ▸ C.oldSafe u hm
  obtain ⟨after,⟨march⟩,exactPaid⟩ :=
    EarlyRun.append_native_resume Z run J.seed seen.last.frame seen.last.kept J.oldInFull inside
  exact ⟨⟨seen,after,march,exactPaid,J.selectedExact ▸ geo.1,geo.2⟩,rfl⟩

noncomputable def taped (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) :
    Tape (NamedEvent T (m+1+p)) C.Payment (m+1+p) (sampled J.todo).length :=
  C.rawTape.receipts.mapFinal (fun seen=>Classical.choose (pay_native (Z:=Z) (J:=J) (C:=C) run seen))

theorem taped_reads (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (tr : List (Fin (m+1+p))) (es : List (NamedEvent T (m+1+p))) (P : C.Payment)
    (seen : (taped (Z:=Z) (J:=J) (C:=C) run).read tr=some (es,P)) :
    P.original.draws=tr ∧ P.original.events=es := by
  let pay := fun (p : C.rawTape.Receipt)=>Classical.choose (pay_native (Z:=Z) (J:=J) (C:=C) run p)
  change (C.rawTape.receipts.mapFinal pay).read tr=some (es,P) at seen
  rw [Tape.map_read] at seen
  cases eq : C.rawTape.receipts.read tr with
  | none => simp [eq] at seen
  | some earlier =>
    obtain ⟨events,ρ⟩ := earlier
    simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl⟩
    have exactSource : (pay ρ).original=ρ := Classical.choose_spec (pay_native (Z:=Z) (J:=J) (C:=C) run ρ)
    rw [exactSource]
    exact Tape.receipt_follows C.rawTape tr events ρ eq

end LightChoice
end HeavyDatedJob
end BHPT.SmallCore.Regular.Layout
