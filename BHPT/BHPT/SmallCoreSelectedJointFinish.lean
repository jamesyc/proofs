module
public import BHPT.SmallCoreSelectedJointCells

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

variable {k : Nat} (X : Z.OriginalSelectedCompletion A V.row k)
    (f : ∀ i,CompletedRow Z (V.roster Z A paint) (cells Z A) A.U Z.restLabels i)
    (member : ∀ i,⟨i,f i⟩∈V.joinedDone Z A H L)
    (live : ∀ i,X.live i=(jobs Z (V.roster Z A paint) (cells Z A) i).fullLive)
    (same : ∀ i u,(X.placed i).image u=(f i).placed.image u)


theorem pair_from_fair {μ ν : Nat}
    (heavy : V.Fair Z A V.heavy paint μ 27)
    (light : V.Fair Z A (fun i=> !V.heavy i) paint ν 27)
    (i : Ix) (a b : Fin 3) (diff : a≠b) :
    mass ((V.row i).date.selected.filter (fun u=>paint i u==a)) (tipCount ((T) i))+
      mass ((V.row i).date.selected.filter (fun u=>paint i u==b)) (tipCount ((T) i))≤6800*K := by
  have charge (c : Fin 3) :
      mass ((V.row i).date.selected.filter (fun u=>paint i u==c)) (tipCount ((T) i))=
      cellCharge c ((V.roster Z A paint).rowSchedule Z i) := by
    unfold cellCharge rowSchedule mass
    rw [DegreeLedger.sum_filter_as_weight,DegreeLedger.sum_filter_as_weight]
    rw [List.map_map]
    simp only [Function.comp_def,decide_eq_true_eq,beq_iff_eq]
    exact ((V.row i).date.sampled_todo.symm.map (fun u=>if paint i u=c then tipCount ((T) i) u else 0)).sum_nat
  rw [charge a,charge b]
  cases h : V.heavy i with
  | true => exact heavy.1 i h a b diff
  | false => exact light.1 i (by simp [h]) a b diff

include member live same in
theorem finish_joined {μ ν : Nat}
    (nonempty : A.U≠[]) (large : ∀ i,2≤((T) i).size)
    (hf : V.Fair Z A V.heavy paint μ 27)
    (lf : V.Fair Z A (fun i=> !V.heavy i) paint ν 27)
    (empty : ∀ i,first.pairs.selected i=[])
    (before : ∀ i,first.pairs.atGuest i=(V.heavyBook Z A i).map Prod.fst)
    (emptyLoad : ∀ x,first.loads x=0)
    (restart : ∀ x,start.load Z x=last.loads x)
    (apart : ∀ x∈W,x∉U)
    (heavy : ∀ x y : Fin N,x≠y→Series (fun i=>if x∈last.pairs.selected i ∧ y∈last.pairs.atGuest i then
      forestLoad (H.selected_issued Z (fun _=>[]) i) x else 0)≤9*K)
    (loads : ∀ x∈U,9800*K≤stop.load Z x ∧ stop.load Z x≤10200*K)
    (light : ∀ x∈U,∀ y∈U,y≠x→mass stop.paidMarks (LightMark.pair x y)≤2*K) :
    Nonempty (Z.PaidLargeTape A k) := by
  refine X.finish_pair nonempty large paint (V.pair_from_fair Z A hf lf) physicalCell
    (V.joined_oriented Z A H L X f member same) ?_
    (V.joined_overlap Z A H L X f member live same empty before apart heavy
      (fun x xm y ym ne=>Nat.le_trans (light x xm y ym (Ne.symm ne)) (by omega)) physicalCell)
  intro x
  rw [← V.joined_load Z A H L X f member same emptyLoad restart x]
  exact (loads _ (List.get_mem _ x)).1

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
