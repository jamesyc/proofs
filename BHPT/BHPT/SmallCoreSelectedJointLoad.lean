module
public import BHPT.SmallCoreSelectedJointOverlap

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch BalancedSchedule

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
    {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "q₀" => (A.U.length+Z.exceptionPassive.length)

namespace SelectedInputFamily
variable (V : Z.SelectedInputFamily A)
local notation "K" => (A.U.length)
local notation "U" => A.U
local notation "W" => Z.restLabels
local notation "Ix" => (Fin A.U.length)
local notation "T" => (fun i : Fin A.U.length => Z.exceptionalFamily (A.U.get i))
local notation "J" => (10^33:Nat)

open HeavyDateRoster ExceptionalSelected.Light
variable {paint : (i : Fin A.U.length)→Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3} {floor : Nat}
    {first last : Z.HeavyWorld A.U.length} {start stop : Z.LightWorld (t:=A.U.length)}
    (H : TracedRun Z (V.roster Z A paint) (cells Z A) A.U Z.restLabels floor (V.heavyIds Z A) first last)
    (L : Z.LightRun (jobs Z (V.roster Z A paint) (cells Z A)) A.U Z.restLabels (V.lightIds Z A) start stop)

local notation "Rows" => (Σ i,CompletedRow Z (V.roster Z A paint) (cells Z A) U W i)

open RegularGreedy

noncomputable def issued (r : Rows) (x : Fin N) : Nat :=
  forestLoad ((jobs Z (V.roster Z A paint) (cells Z A) r.1).originalSelected.map
    (fun u=>(r.2.placed.image u,tipCount ((T) r.1) u))) x

theorem light_read (x : Fin N) :
    stop.load Z x=start.load Z x+mass (L.completedRows Z last.pairs) (fun r=>V.issued Z A r x) := by
  generalize V.lightIds Z A = I at L
  induction L with
  | done => simp [LightRun.completedRows,mass]
  | @step i I S U₁ qBan wBan C B rest ih =>
    rw [ih,LightRun.completedRows]
    have single : (S.advance Z (jobs Z (V.roster Z A paint) (cells Z A)) i B).load Z x=
        S.load Z x+V.issued Z A (paint:=paint)
          ⟨i,CompletedRow.ofPostNative Z (V.roster Z A paint)
            (S.postNative Z (jobs Z (V.roster Z A paint) (cells Z A)) last.pairs i B)⟩ x :=
      (S.postNative Z (jobs Z (V.roster Z A paint) (cells Z A)) last.pairs i B).headLoad x
    rw [single,Nat.add_assoc]
    rfl

theorem heavy_read (x : Fin N) :
    last.loads x=first.loads x+mass (H.completed Z) (fun r=>V.issued Z A r x) := by
  generalize V.heavyIds Z A = I at H
  induction H with
  | done => simp [TracedRun.completed,mass]
  | @add i I S U₁ ban row rest ih =>
    rw [ih,TracedRun.completed]
    have single : final S.loads row.paid.bill x=
        S.loads x+V.issued Z A (paint:=paint)
          ⟨i,CompletedRow.ofReceipt Z (V.roster Z A paint) row⟩ x := by
      rw [final_bill_sum,exact_mapped_bill row.paid.bill _ _ _ row.paid.readback row.paid.charged]
      rfl
    change final S.loads row.paid.bill x+_ = _
    rw [single,Nat.add_assoc]
    rfl

variable {k : Nat} (X : Z.OriginalSelectedCompletion A V.row k)
    (f : ∀ i,CompletedRow Z (V.roster Z A paint) (cells Z A) A.U Z.restLabels i)
    (member : ∀ i,⟨i,f i⟩∈V.joinedDone Z A H L)
    (live : ∀ i,X.live i=(jobs Z (V.roster Z A paint) (cells Z A) i).fullLive)
    (same : ∀ i u,(X.placed i).image u=(f i).placed.image u)


include member same in
theorem joined_load (empty : ∀ x,first.loads x=0) (paid : ∀ x,start.load Z x=last.loads x)
    (x : Ix) :
    stop.load Z ((U).get x)=mass (List.finRange K) (X.originalWeight x) := by
  rw [V.light_read Z A (last:=last) L,paid,V.heavy_read Z A H,empty,Nat.zero_add,←mass_append_exact]
  have nd := (V.joined_names Z A H L).nodup_iff.mpr (List.nodup_finRange _)
  apply Eq.trans _ (((V.joined_names Z A H L).map (X.originalWeight x)).sum_nat)
  unfold mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,r⟩ rm
  have eq := actual_terminal_row_unique _ nd rm (member i)
  subst r
  unfold issued forestLoad OriginalSelectedCompletion.originalWeight
  simp only [Function.comp_apply,mass,List.map_map]
  exact (((V.row i).date.sampled_todo.map (fun u=>if (f i).placed.image u=(U).get x then tipCount ((T) i) u else 0)).sum_nat).trans
      (congrArg List.sum (List.map_congr_left (fun u _=>by rw [same])))

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
