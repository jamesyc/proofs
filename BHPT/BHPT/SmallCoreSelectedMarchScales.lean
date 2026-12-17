module
public import BHPT.SmallCoreExceptionalHeavyNativeMarch
public import BHPT.SmallCoreSelectedFirstWorld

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

variable {k : Nat} (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)
    (I : Z.SpreadStart A B k) (P : V.Prices Z A)
include I P in
theorem full_injection (i : Ix) :
    100*((V.row i).date.selected.length+(V.row i).date.aux.length)≤K := by
  have lower : mass (V.row i).date.selected (fun _=>10^50)≤10009*K :=
    Nat.le_trans (DegreeLedger.sum_map_le _ (fun _=>10^50) (tipCount ((T) i)) (fun u um=>
      ((A.M.original _ (List.get_mem _ i)).bounds u
        ((V.row i).source (List.mem_append_left _ um))).1))
      (((V.row i).chosen_weight_bracket (bounds Z A I.shape)).2)
  rw [mass_const] at lower
  have aux := P.aux_size Z A V i
  omega


local notation "O" => Z.exceptionalLabels
variable {back : List (Edge (m+1+p))} (inside : ∀e∈back,onPanel Z.exceptionalLabels e)
include inside in
theorem zero_reverse (x) (hx : x∈O) :
    targetsInto (Z.internalDebits++back) W x=[] := by
  rw [target_into_append,no_rest_targets Z back x inside,List.append_nil]
  apply cross_targets_empty Z.internalDebits [x] W x (by simp)
  rintro e em ⟨⟨a,am,ae⟩,_⟩
  have key : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
    rw [Orientation.name,ite_eq_left (show e.low.val≤e.high.val from Nat.le_of_lt e.property)]
    exact List.mem_map.mpr ⟨e,em,rfl⟩
  have ax := List.mem_singleton.mp am
  rcases ae with h|h
  · exact Z.exceptional_no_internal ((ax.symm.trans h) ▸ hx)
      (Z.hit_internal_name (Orientation.name_swap (e.high,e.low) ▸ key))
  exact Z.exceptional_no_internal ((ax.symm.trans h) ▸ hx) (Z.hit_internal_name key)

include inside in
theorem zero_forward (x) (hx : x∈W) :
    targetsInto (Z.internalDebits++back) U x=[] := by
  apply cross_targets_empty _ W U x hx
  rintro e em ⟨⟨a,aw,ae⟩,⟨y,yu,ye⟩⟩
  rcases List.mem_append.mp em with ei|eb
  · have key : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
      rw [Orientation.name,ite_eq_left (show e.low.val≤e.high.val from Nat.le_of_lt e.property)]
      exact List.mem_map.mpr ⟨e,ei,rfl⟩
    have yo : y∈O:=List.mem_append_left _ (A.peel.remain yu)
    rcases ye with h|h
    · exact Z.exceptional_no_internal (h ▸ yo)
        (Z.hit_internal_name (Orientation.name_swap (e.high,e.low) ▸ key))
    exact Z.exceptional_no_internal (h ▸ yo) (Z.hit_internal_name key)
  exact off_rest Z e (inside e eb) a aw ae

def actualTariff (k : Nat) : HeavyDateRoster.GuardTariffs :=
  ⟨Z.restLabels.length/6,coreBudget n Paper.R,tipStop n,k/2⟩

noncomputable def native_scales_for (ix : List Ix) (kind : (i : Ix)→Fin ((T) i).order→Fin 3)
    (baseHeads : Fin N→Nat) (fixed : List (Fin N×Nat))
    (head : ∀ x∈U,baseHeads x≤J*K)
    (passive : ∀ x∈Z.exceptionPassive,forestLoad fixed x≤K/10^40) :
    HeavyDateRoster.NativeMarchScales Z (V.roster Z A kind)
      (C:=cells Z A) (Q:=U) («W»:=W) (back:=back) (tariff:=actualTariff Z k)
      (baseHeads:=baseHeads) K ix fixed := by
  have big := I.envelope Z A B
  have outside := List.nodup_append.mp Z.exception_separate
  have qnd := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  have wide : 10^108*(Z.roster.debris.length+width n Paper.R)≤Z.restLabels.length := by
    apply Z.actual_rest_rate
    have r : ((10^108:Nat):Rat)*BlockClass.theta Paper.R≤5*Paper.farRate/8 := by decide +kernel
    have beta := I.βlarge
    exact Rat.le_trans r (by grind)
  have depth := Z.actual_deep_roster A.peel I.scale I.ok
    (by have h:=I.shape;intro e;rw [e,List.length_nil] at h;omega) I.shape
  have pos : 1≤K := Nat.le_trans (by decide +kernel) depth
  have prof := Z.exceptional_profile I.scale I.ok A.peel.remain
  refine ⟨fun i=>(V.row i).date.selected.length,fun _=>coreBudget n Paper.R,
    Z.restLabels.length/4,0,width n Paper.R,rfl,by omega,
    fun _ _=>by omega,fun i _=>V.full_injection Z A B I P i,by omega,?_,by omega,
    (fun x xw xu=>outside.2.2 x (List.mem_append_left _ (A.peel.remain xu)) x xw rfl),
    qnd,outside.2.1,?_,fun _ _=>Nat.le_refl _,fun i _=>V.visibleAux i,?_,by omega,?_,?_,head,
    ?_,?_,?_,?_,?_,fun i _=>(prof _ (List.get_mem _ i)).1⟩
  · simp only [actualTariff]
    omega
  · intro i _
    have h := (V.row i).date.allCore.length_eq
    rw [List.length_append,List.length_append] at h
    have fit := (prof _ (List.get_mem _ i)).2.2.1
    change (V.row i).date.donors.length+(V.row i).date.later.length≤_
    omega
  · intro x hx
    rw [zero_forward Z A inside x hx];exact Nat.le_refl _
  · intro x _
    rw [target_into_append,no_rest_targets Z back x inside,List.append_nil]
    exact Nat.le_trans (List.length_filter_le ..) (Z.internal_rest_bound x)
  · intro x hx
    rw [zero_reverse Z inside x (List.mem_append_left _ (A.peel.remain hx)),List.length_nil,Nat.mul_zero]
    exact Nat.zero_le _
  · intro i _ u um off
    have xs := P.scope i ((V.row i).core.image u,tipCount ((T) i) u)
      (List.mem_map.mpr ⟨u,um,rfl⟩)
    have xp := (List.mem_append.mp xs).resolve_left off
    have xo : (V.row i).core.image u∈O := List.mem_append_right _ xp
    refine ⟨fun h=>outside.2.2 _ xo _ h rfl,?_⟩
    simp only [roster]
    rw [zero_reverse Z inside _ xo,List.length_nil,Nat.zero_add]
    exact passive _ xp
  · simp only [actualTariff];omega
  · simp only [actualTariff,tipStop];omega
  · intro i _ u _
    exact Nat.le_trans (core_row_cap _ _) (prof _ (List.get_mem _ i)).2.2.2
  · intro i _ u _
    exact Z.actual_surviving_tip_half A.peel I.half _ (List.get_mem _ i) u
noncomputable def native_scales (kind : (i : Ix)→Fin ((T) i).order→Fin 3)
    (baseHeads : Fin N→Nat) (fixed : List (Fin N×Nat))
    (head : ∀ x∈U,baseHeads x≤J*K)
    (passive : ∀ x∈Z.exceptionPassive,forestLoad fixed x≤K/10^40) :
    HeavyDateRoster.NativeMarchScales Z (V.roster Z A kind)
      (C:=cells Z A) (Q:=U) («W»:=W) (back:=back) (tariff:=actualTariff Z k)
      (baseHeads:=baseHeads) K (V.heavyIds Z A) fixed :=
  V.native_scales_for Z A B I P inside (V.heavyIds Z A) kind baseHeads fixed head passive
end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
