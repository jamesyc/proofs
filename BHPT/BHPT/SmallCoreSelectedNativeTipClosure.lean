module
public import BHPT.SmallCoreSelectedLightTips
public import BHPT.SmallCoreSelectedTipJoin
public import BHPT.SmallCoreExceptionalHeavyMounted

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster.CompletedRow
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family t} (A : Z.HeavyDateRoster trees)

theorem tips_to_delta {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t}
    (row : CompletedRow Z A C U W i) :
    row.tips.Perm (tipDelta row.placed W (A.old i)) := by
  have nd : (A.old i).Nodup := by
    have all := row.cover.nodup_iff.mpr ((List.nodup_finRange _).filter _)
    have subset := (List.nodup_append.mp all).2.1
    exact (old_names_perm Z A C i).nodup_iff.mp subset
  have oldest := prepay_eq_tipChargeOn (A.image i) W nd
    (fun _ h=>row.cover.mem_iff.mp (old_in_frame Z A C i h))
  have goal := row.tipOriginal.trans (prepay_eq_tipCharge _ _ row.cover)
  have swapped : (row.tips++tipChargeOn (A.image i) W).Perm (tipCharge row.placed W) :=
    (List.perm_append_comm (l₁:=row.tips) (l₂:=tipChargeOn (A.image i) W)).trans
      ((oldest.symm.append_right _).trans goal)
  exact (List.perm_append_right_iff _).mp (swapped.trans (row.tip_delta Z A W).symm)

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster.CompletedRow

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family t} (H : Z.HeavyDateRoster trees)

theorem LightRun.exact_invoice {C : Fin 3→List (Fin N)} {U W : List (Fin N)}
    (pairs : HeavyPairBook t (Fin N)) {I : List (Fin t)} {B E : Z.LightWorld (t:=t)}
    (L : Z.LightRun (HeavyDateRoster.jobs Z H C) U W I B E) :
    E.invoice.Perm ((L.completedRows Z pairs).flatMap (fun r=>r.2.tips)++B.invoice) := by
  induction L with
  | done => exact .refl _
  | @step i I S T qBan wBan choice pay rest ih =>
    let r := (HeavyDateRoster.CompletedRow.ofPostNative Z H
      (S.postNative Z (HeavyDateRoster.jobs Z H C) pairs i pay))
    let xs := (rest.completedRows Z pairs).flatMap (fun r=>r.2.tips)
    have same : pay.newTips.Perm r.tips := by
      have actual := pay.exact_tips
      have init : (tipChargeOn (HeavyDateRoster.jobs Z H C i).seed W).Perm (tipChargeOn (H.image i) W) := by
        let J := HeavyDateRoster.jobs Z H C i
        have old := HeavyDateRoster.CompletedRow.old_names_perm Z H C i
        have same := PartialEmbedding.prepay_reindexed J.seed (H.image i) old (fun _ _=>rfl) W (tipCount (trees i))
        have nd : (H.old i).Nodup := by
          have full := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
          exact old.nodup_iff.mp (List.nodup_append.mp full).2.1
        have incl : H.old i⊆(trees i).coreLabels := fun _ u=>r.cover.mem_iff.mp
          (HeavyDateRoster.CompletedRow.old_in_frame Z H C i u)
        have inc : J.old⊆(trees i).coreLabels := fun _ u=>incl (old.mem_iff.mp u)
        exact (prepay_eq_tipChargeOn J.seed W (old.nodup_iff.mpr nd) inc).symm.trans
          (same.trans (prepay_eq_tipChargeOn (H.image i) W nd incl))
      have n := actual.trans (List.Perm.of_eq (tipChargeOn_exact _ _ r.cover.symm.subset))
      have eq : tipCharge r.placed W=tipCharge pay.original.last.frame W := rfl
      have out := (init.append_left _).symm.trans (n.trans (.of_eq eq.symm))
      exact ((List.perm_append_right_iff _).mp (out.trans (r.tip_delta Z H W).symm)).trans
        (r.tips_to_delta Z H).symm
    have mid : (xs++(pay.newTips++S.invoice)).Perm ((r.tips++xs)++S.invoice) := by
      have commute := (List.perm_append_comm (l₁:=xs) (l₂:=r.tips)).append_right S.invoice
      exact (same.append_left xs |>.append_right S.invoice |> fun step => by
        simpa only [List.append_assoc] using step.trans commute)
    apply ih.trans
    simpa only [LightRun.completedRows,List.flatMap_cons,r,xs,LightWorld.advance] using mid

end BHPT.SmallCore.Regular.Layout
