module
public import BHPT.SmallCoreSelectedFrameFinish

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf DiffuseOwner

variable {m w : Nat} {F : Family m} {H A : Graph w}
    {Q : Frames F H} {label : Fin m→Fin w} {S : SelectedSites Q label} {cell : Fin m→Fin 3}
    {labelInj : ∀ ⦃a b⦄,label a=label b→a=b}
    (P : S.PaidFrames cell A labelInj)

theorem SelectedSites.PaidFrames.retained_parent (i : Fin m) (u : Fin (F i).order)
    (up : u∈(P.next i).pending) :
    (P.next i).parent u=(Q i).parent u :=
  (Q i).onlyParent u ((P.pending_exact i u).mp up).1 _ ((P.next i).parentEdge u up)

/-- All per-guest remaining leaf loads are obtained by removing the
selected run's actual paid tip names. Parent regrouping cannot change
a surviving original tip's true parent. -/
theorem SelectedSites.PaidFrames.retained_bucket (i : Fin m) (r : Fin (F i).order) :
    (bucket (P.next i).pending (P.next i).parent r).Perm
      ((bucket (Q i).pending (Q i).parent r).filter
        (fun u=>decide (u∉(requestList (out:=P.trace) S.tape i).map (fun row=>row.1.2)))) := by
  apply (List.perm_ext_iff_of_nodup ((P.next i).pendingND.filter _)
    (((Q i).pendingND.filter _).filter _)).mpr
  intro u
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨np,par⟩
    have old := (P.pending_exact i u).mp np
    exact ⟨⟨old.1,(P.retained_parent i u np).symm.trans par⟩,old.2⟩
  · rintro ⟨⟨old,par⟩,unpaid⟩
    have np := (P.pending_exact i u).mpr ⟨old,unpaid⟩
    exact ⟨np,(P.retained_parent i u np).trans par⟩

/-- The next typed frame's original paid ledger is the previous ledger
plus exactly the current selected clique, as an aggregate permutation.
It retains all previously paid source edges, not just their counts. -/
theorem SelectedSites.PaidFrames.global_invoice :
    (((List.finRange m).flatMap (fun i=>(Q i).placed.payment (fun _=>true)))++
      selectedDebit P.run label labelInj).Perm
    ((List.finRange m).flatMap (fun i=>(P.next i).placed.payment (fun _=>true))) := by
  have distribute (L : List (Fin m)) :
      ((L.flatMap (fun i=>(Q i).placed.payment (fun _=>true)))++
        L.flatMap (guestDebit P.run labelInj)).Perm
      (L.flatMap (fun i=>((Q i).placed.payment (fun _=>true))++guestDebit P.run labelInj i)) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.flatMap_cons]
      have swap := (List.perm_append_comm
        (l₁:=L.flatMap fun i=>(Q i).placed.payment (fun _=>true))
        (l₂:=guestDebit P.run labelInj i)).append_right (L.flatMap (guestDebit P.run labelInj))
      have step := swap.append_left ((Q i).placed.payment (fun _=>true))
      have tail := (ih.append_left (guestDebit P.run labelInj i)).append_left ((Q i).placed.payment (fun _=>true))
      simp only [List.append_assoc] at step tail ⊢
      exact step.trans tail
  have row (L : List (Fin m)) :
    (L.flatMap (fun i=>((Q i).placed.payment (fun _=>true))++guestDebit P.run labelInj i)).Perm
      (L.flatMap (fun i=>(P.next i).placed.payment (fun _=>true))) := by
    induction L with
    | nil => simp
    | cons i L ih => exact (P.invoice i).append ih
  exact ((P.guest_split.symm.append_left _).trans (distribute _)).trans (row _)

end BHPT.SmallCore.ExceptionalSelected
