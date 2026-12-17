module
public import BHPT.SmallCoreSelectedJointBalance
public import BHPT.SmallCoreExceptionalLightCompletion

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch BalancedSchedule

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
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

noncomputable def joinedDone :
    List ((i : Ix) × CompletedRow Z (V.roster Z A paint) (cells Z A) U W i) :=
  H.completed Z ++ L.completedRows Z last.pairs

theorem joined_names : ((V.joinedDone Z A H L).map Sigma.fst).Perm (List.finRange K) := by
  rw [joinedDone,List.map_append,H.completed_names Z,L.completed_ids Z]
  exact V.split_ids Z A

theorem joined_bill {paid : List (Edge N)} (initial : first.paid.Perm paid)
    (linked : start.history.Perm last.paid) :
    stop.history.Perm (paid++(V.joinedDone Z A H L).flatMap (fun d=>d.2.deltas)) := by
  rw [joinedDone,List.flatMap_append,← List.append_assoc]
  exact (L.completed_debits Z last.pairs).trans
    ((linked.trans ((H.completed_debits Z).trans (initial.append_right _))).append_right _)

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
