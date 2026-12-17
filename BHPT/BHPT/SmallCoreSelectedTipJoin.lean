module
public import BHPT.SmallCoreExceptionalHeavyCompletedRows
public import BHPT.SmallCoreNativeTipReplay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster.CompletedRow
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family t} (A : Z.HeavyDateRoster trees)
  {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t}
  (row : CompletedRow Z A C U W i)

theorem old_names_perm (cells : Fin 3→List (Fin N)) (j : Fin t) : (jobs Z A cells j).old.Perm (A.old j) := by
  change ((A.date j).done.map Prod.fst++(A.date j).aux).Perm _
  rw [(A.date j).done_names]
  exact (A.date j).oldNames

theorem old_in_frame (cells : Fin 3→List (Fin N)) (j : Fin t) : (A.old j)⊆(jobs Z A cells j).fullLive :=
  fun _ hu=>(jobs Z A cells j).oldInFull Z ((old_names_perm Z A cells j).mem_iff.mpr hu)

theorem tip_delta {C : Fin 3→List (Fin N)} {U W : List (Fin N)} {i : Fin t} (row : CompletedRow Z A C U W i) (S : List (Fin N)) :
    (tipDelta row.placed S (A.old i)++tipChargeOn (A.image i) S).Perm
       (tipCharge row.placed S) :=
  (tip_delta_split (A.image i) row.placed S (old_in_frame Z A C i) row.kept).trans
    (List.Perm.of_eq (tipChargeOn_exact _ _ row.cover.symm.subset))

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster.CompletedRow

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner Regular.Layout.SpreadMarch ExceptionalSelected
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family t} (A : Z.HeavyDateRoster trees)
  {C : Fin 3→List (Fin N)} {U W : List (Fin N)}

theorem completed_tip_ledger {C : Fin 3→List (Fin N)} {U W : List (Fin N)} (S : List (Fin N))
    (done : List ((i : Fin t)×HeavyDateRoster.CompletedRow Z A C U W i))
    (names : (done.map Sigma.fst).Perm (List.finRange t)) :
    (done.flatMap (fun d=>tipDelta d.2.placed S (A.old d.1))++
      (List.finRange t).flatMap (fun i=>tipChargeOn (A.image i) S)).Perm
      (done.flatMap (fun d=>tipCharge d.2.placed S)) := by
  have shift := (names.symm.map (fun i=>tipChargeOn (A.image i) S)).flatten
  have fold : ∀ L : List ((i : Fin t)×HeavyDateRoster.CompletedRow Z A C U W i),
      (L.flatMap (fun d=>tipDelta d.2.placed S (A.old d.1))++
        L.flatMap (fun i=>tipChargeOn (A.image i.1) S)).Perm
        (L.flatMap (fun d=>tipCharge d.2.placed S)) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons]
      let x := tipDelta a.2.placed S (A.old a.1)
      let y := tipChargeOn (A.image a.1) S
      let l := L.flatMap (fun d=>tipDelta d.2.placed S (A.old d.1))
      let r := L.flatMap (fun i=>tipChargeOn (A.image i.1) S)
      have commute : ((x++l)++(y++r)).Perm ((x++y)++(l++r)) := by
        simpa only [List.append_assoc] using
          ((List.perm_append_comm (l₁:=l) (l₂:=y)).append_right r).append_left x
      exact commute.trans ((a.2.tip_delta Z A S).append ih)
  have eq : ((List.finRange t).flatMap (fun i=>tipChargeOn (A.image i) S)).Perm
      (done.flatMap (fun i=>tipChargeOn (A.image i.1) S)) := by
    simpa only [List.map_map,List.flatMap_def,Function.comp_def] using shift
  exact (eq.append_left _).trans (fold done)

end BHPT.SmallCore.Regular.Layout
