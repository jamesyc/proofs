module
public import BHPT.SmallCoreSelectedJointRun
public import BHPT.SmallCoreOriginalSelectedWorldJoin
public import BHPT.SmallCoreExceptionalLightCompletedBudget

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

theorem original_heavy_pair
    (empty : ∀ i,first.pairs.selected i=[])
    (before : ∀ i,first.pairs.atGuest i=(V.heavyBook Z A i).map Prod.fst)
    (apart : ∀ x∈W,x∉U)
    (x y : Fin N) (yq : y∈U)
    (bound : Series (fun i=>if x∈last.pairs.selected i ∧ y∈last.pairs.atGuest i then
      forestLoad (H.selected_issued Z (fun _=>[]) i) x else 0)≤9*K) :
    mass (H.completed Z) (fun row=>originalLightPair Z row x y)≤9*K := by
  let score := fun i=>if x∈last.pairs.selected i ∧ y∈last.pairs.atGuest i then
      forestLoad (H.selected_issued Z (fun _=>[]) i) x else 0
  have nd : (V.heavyIds Z A).Nodup := (List.nodup_finRange _).filter _
  have key : mass (H.completed Z) (fun row=>originalLightPair Z row x y) =
      mass ((H.completed Z).map Sigma.fst) score := by
    unfold mass
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,r⟩ rm
    have hi : i∈V.heavyIds Z A := (H.completed_names Z) ▸
      (show i∈(H.completed Z).map Sigma.fst from List.mem_map.mpr ⟨_,rm,rfl⟩)
    have old : ∀ z∈U, z∈first.pairs.atGuest i ↔ z∈((V.row i).date.aux.map (V.row i).core.image) := by
      intro z zm
      rw [before,(V.heavy_dates Z A i hi).mem_iff]
      simp [zm]
    have occurs := H.atGuest_actual_iff Z nd i r rm old (V.donorAncestors i) apart yq
    have src := H.issued_from_completed Z (fun _=>[]) nd i r rm
    rw [List.append_nil] at src
    have eq := DonorMeters.forestLoad_perm (src.trans
      (((V.roster Z A paint).date i).sampled_todo.symm.map (fun u=>(r.placed.image u,tipCount ((T) i) u)))) x
    let bill := H.selected_issued Z (fun _=>[]) i
    change (if y∈(jobs Z (V.roster Z A paint) (cells Z A) i).fullLive.map r.placed.image then
      forestLoad ((sampled ((V.roster Z A paint).date i).todo).map (fun u=>(r.placed.image u,tipCount ((T) i) u))) x else 0)=
      (if x∈last.pairs.selected i ∧ y∈last.pairs.atGuest i then forestLoad bill x else 0)
    simp only [←eq,←occurs]
    by_cases hx : x∈last.pairs.selected i
    · simp [hx,bill]
    have none : x∉bill.map Prod.fst := by
      rw [show bill.map Prod.fst=last.pairs.selected i from H.selected_issued_exact Z (fun _=>[]) (fun i=>(empty i).symm) i]
      exact hx
    have zero : forestLoad bill x=0 := by
      unfold forestLoad mass
      have e := List.map_congr_left (l:=bill)
        (f:=fun r=>if r.1=x then r.2 else 0) (g:=fun _=>0)
        (fun a am=>ite_eq_right (fun h=>none (List.mem_map.mpr ⟨a,am,h⟩)))
      rw [e]
      change mass bill (fun _=>0)=0
      rw [mass_const,Nat.zero_mul]
    change (if _ then forestLoad bill x else 0)=_
    simp [zero]
  rw [key,H.completed_names Z]
  apply Nat.le_trans (mass_sublist (List.filter_sublist) score)
  simpa only [mass,List.finRange,List.map_ofFn,Function.comp_def,score,Series] using bound

variable {k : Nat} (X : Z.OriginalSelectedCompletion A V.row k)
    (f : ∀ i,CompletedRow Z (V.roster Z A paint) (cells Z A) A.U Z.restLabels i)
    (member : ∀ i,⟨i,f i⟩∈V.joinedDone Z A H L)
    (live : ∀ i,X.live i=(jobs Z (V.roster Z A paint) (cells Z A) i).fullLive)
    (same : ∀ i u,(X.placed i).image u=(f i).placed.image u)

include member live same in
theorem original_pairs (rows : List Rows) (inside : ∀ r∈rows,r∈V.joinedDone Z A H L)
    (x y : Ix) :
    mass rows (fun r=>originalLightPair Z r ((U).get x) ((U).get y)) =
    mass (rows.map Sigma.fst) (fun i=>if X.blocked y i then X.originalWeight x i else 0) := by
  have nd := (V.joined_names Z A H L).nodup_iff.mpr (List.nodup_finRange _)
  unfold mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,r⟩ rm
  have eq := actual_terminal_row_unique _ nd (inside _ rm) (member i)
  subst r
  have seen : (X.live i).map (X.placed i).image=
      (jobs Z (V.roster Z A paint) (cells Z A) i).fullLive.map (f i).placed.image :=
    (congrArg (fun l=>l.map (X.placed i).image) (live i)).trans (congrArg (fun g=>(jobs Z (V.roster Z A paint) (cells Z A) i).fullLive.map g) (funext (same i)))
  have price : forestLoad ((jobs Z (V.roster Z A paint) (cells Z A) i).originalSelected.map
      (fun u=>((f i).placed.image u,tipCount ((T) i) u))) ((U).get x)=X.originalWeight x i := by
    unfold forestLoad OriginalSelectedCompletion.originalWeight mass
    rw [List.map_map]
    exact (((V.row i).date.sampled_todo.map (fun u=>if (f i).placed.image u=(U).get x then tipCount ((T) i) u else 0)).sum_nat).trans
      (congrArg List.sum (List.map_congr_left (fun u _=>by rw [same])))
  change (if (U).get y∈(jobs Z (V.roster Z A paint) (cells Z A) i).fullLive.map (f i).placed.image then
      forestLoad ((jobs Z (V.roster Z A paint) (cells Z A) i).originalSelected.map
      (fun u=>((f i).placed.image u,tipCount ((T) i) u))) ((U).get x) else 0)=
      (if X.blocked y i then X.originalWeight x i else 0)
  simp only [price,OriginalSelectedCompletion.blocked,decide_eq_true_eq,seen]

include member live same in
theorem joined_overlap
    (empty : ∀ i,first.pairs.selected i=[])
    (before : ∀ i,first.pairs.atGuest i=(V.heavyBook Z A i).map Prod.fst)
    (apart : ∀ x∈W,x∉U)
    (heavy : ∀ x y : Fin N,x≠y→Series (fun i=>if x∈last.pairs.selected i ∧ y∈last.pairs.atGuest i then
      forestLoad (H.selected_issued Z (fun _=>[]) i) x else 0)≤9*K)
    (light : ∀ x∈U,∀ y∈U,x≠y→mass stop.paidMarks (LightMark.pair x y)≤11*K)
    (cell : Ix→Fin 3) (y x : Ix) (inc : x∈incoming cell y) :
    mass (List.finRange K) (fun i=>if X.blocked y i then X.originalWeight x i else 0)≤20*K := by
  have neq (a b : Ix) (h : a≠b) : (U).get a≠(U).get b := by
    have nd := (List.nodup_append.mp (active_geometry Z A.peel).1).1
    exact fun eq=>h (Fin.ext (nd.eq_of_getElem_eq a.isLt b.isLt eq))
  refine X.overlap_join V.heavy (δh:=9*K) (δl:=11*K) (by omega) ?_ ?_ cell y x inc
  · intro b a ne
    have h := V.original_pairs Z A H L X f member live same (H.completed Z)
      (fun _ rm=>List.mem_append_left _ rm) a b
    rw [H.completed_names Z] at h
    rw [← h]
    exact V.original_heavy_pair Z A H empty before apart _ _ (List.get_mem _ b) (heavy _ _ (neq a b ne))
  intro b a ne
  have h := V.original_pairs Z A H L X f member live same (L.completedRows Z last.pairs)
    (fun _ rm=>List.mem_append_right _ rm) a b
  rw [L.completed_ids Z] at h
  rw [←h]
  have old : ∀ i,∀ u∈(jobs Z (V.roster Z A paint) (cells Z A) i).old,
      (jobs Z (V.roster Z A paint) (cells Z A) i).seed.image u∈U→
        u∈(jobs Z (V.roster Z A paint) (cells Z A) i).originalAux := by
    intro i u um im
    change u∈(V.row i).date.done.map Prod.fst++(V.row i).date.aux at um
    rw [(V.row i).date.done_names] at um
    exact (List.mem_append.mp um).resolve_left (fun d=>apart _ (V.donorAncestors i u d) im)
  have sum := L.paid_overlap_sum Z last.pairs old apart ((U).get a) ((U).get b) (List.get_mem _ b) (neq a b ne)
  exact Nat.le_trans (Nat.le_add_left _ _) (sum ▸ light _ (List.get_mem _ a) _ (List.get_mem _ b) (neq a b ne))

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
