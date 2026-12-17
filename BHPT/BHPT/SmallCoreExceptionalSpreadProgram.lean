module
public import BHPT.SmallCoreExceptionalSpreadTimeline

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

noncomputable abbrev spreadLabels := A.M.labelList .spread

theorem unassisted_spread_fresh (active : p≤20*(spreadLabels Z A).length) :
    ∀ e,crossHits (spreadLabels Z A) Z.exceptionPassive e →
      e∈(debitForest Z.hostGraph (Z.internalDebits++A.last)).edges := by
  have ⟨_,_,apart⟩ := active_geometry Z A.peel
  let S := spreadLabels Z A
  have sep : ∀ x∈S,x∉Z.exceptionPassive := fun x h => apart x (label_sub Z A.M .spread h)
  have singleApart : ∀ x∈A.M.labelList .single,x∉Z.exceptionPassive :=
    fun x h => apart x (label_sub Z A.M .single h)
  have cyclicApart : ∀ x∈A.M.labelList .cyclic,x∉Z.exceptionPassive :=
    fun x h => apart x (label_sub Z A.M .cyclic h)
  have off (x) (hx : x∈S) : x∉A.M.assisted := by
    unfold AuxMenu.assisted
    rw [ite_eq_right (Nat.not_lt.mpr active),List.append_nil]
    split
    · exact label_separate Z A.M .spread .cyclic (by decide) x hx
    · simp
  intro e ce
  have h := cross_on_panel sep ce
  have enlarge : S++Z.exceptionPassive⊆A.U++Z.exceptionPassive := fun _ hm =>
    (List.mem_append.mp hm).elim (fun k => List.mem_append_left _ (label_sub Z A.M .spread k))
      (List.mem_append_right _)
  have fresh := A.pre.survives e ⟨enlarge h.1,enlarge h.2⟩ (cross_misses_cut sep off ce)
  have bill := A.afterSingle.append_left Z.internalDebits
  rw [←List.append_assoc] at bill
  have single := A.singles
  have noSingle : e∉A.singlesPaid := fun em =>
    avoid_other_group sep singleApart (label_separate Z A.M .spread .single (by decide)) ce
      ((Z.single_payment_exact A.M single singleApart e).mp em)
  have half := (rel_fresh bill noSingle).mpr fresh
  rcases A.cyclic with ⟨_,same⟩|⟨C,same⟩
  · rwa [same]
  · rw [←same]
    have endBill := C.billing.append_left Z.internalDebits
    rw [←List.append_assoc] at endBill
    apply (rel_fresh endBill ?_).mpr half
    intro em
    exact avoid_other_group sep cyclicApart (label_separate Z A.M .spread .cyclic (by decide)) ce
      ((C.exact_cut Z A.M e).mp em)

structure NativeSpreadProgram where
  positive : 0<p
  large : 10^50<p
  labelND : (spreadLabels Z A).Nodup
  source : (x : Fin (m+1+p)) → (hx : x∈spreadLabels Z A) → Z.SpreadOriginalJob A.M x hx
  timeline : ∀ x (hx : x∈spreadLabels Z A),
    SpreadTimeline (Z.exceptionalFamily x)
      (A.M.original x ((A.M.in_group x .spread).mp hx).1).root
      (source x hx).sample (source x hx).extra (source x hx).chosen
  fresh : ∀ e,crossHits (spreadLabels Z A) Z.exceptionPassive e →
    e∈(debitForest Z.hostGraph (Z.internalDebits++A.last)).edges

theorem native_spread_program (Rbig : 10^20≤R)
    (pSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) (n0 : 0<n)
    (active : p≤20*(spreadLabels Z A).length)
    (nonempty : spreadLabels Z A≠[]) : Nonempty (Z.NativeSpreadProgram A) := by
  have ⟨nd,_,_⟩ := active_geometry Z A.peel
  obtain ⟨stock,_⟩ := Z.native_auxiliary_budget_all A.peel.remain (List.nodup_append.mp nd).1 Rbig pSmall
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  let T := Z.exceptionalFamily x
  let S := A.M.original x ((A.M.in_group x .spread).mp hx).1
  have non : S.roster≠[] := by
    intro h
    have base := S.weight
    rw [h] at base
    simp [mass] at base
    omega
  obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil _ non
  have c := spread_case Z A.M hx
  have huge : 10^50<p := Nat.lt_of_le_of_lt (S.bounds u um).1 (c.1 u um)
  let source (x : Fin (m+1+p)) (hx : x∈spreadLabels Z A) :=
    Classical.choice (Z.choose_spread_original A.M hx stock)
  refine ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) huge,huge,(List.nodup_append.mp nd).1.filter _,source,
    ?_,Z.unassisted_spread_fresh A active⟩⟩
  intro x hx
  let J := source x hx
  have belongs := (A.M.original x ((A.M.in_group x .spread).mp hx).1).core
  exact Classical.choice (exact_spread_timeline _ _ _ _ J.distinct
    (fun _ h => belongs (J.support h)) J.order)

end BHPT.SmallCore.Regular.Layout
