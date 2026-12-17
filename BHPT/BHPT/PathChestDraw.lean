module
public import BHPT.PathChestLogSample

@[expose] public section

/-! A test inspects exactly one coin at any selected label. No
independence across tests is assumed; all three role classes use
the very same draw on physical labels. -/

namespace BHPT.PathCase.Engine.Draw
open Coins Nibble TerminalMoments
variable {α : Type} [DecidableEq α]

def ask (n : Nat) (np : 0 < n) (x : α) : TestTerm α :=
  ⟨[(x,true)],(n:Rat)⁻¹,Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr np))⟩

def terms (L : List α) (np : 0 < L.length) (f : α → Bool) :=
  (L.filter f).map (ask L.length np)

variable {L : List α} (np : 0 < L.length) (f : α → Bool)

theorem separated (nd : L.Nodup) (a : α) :
    ((terms L np f).filter (fun t => t.inspects a)).length ≤ 1 := by
  rw [terms,List.filter_map,List.length_map]
  refine List.Nodup.length_le_of_subset (((nd.filter f).filter _)) (l₂ := [a]) ?_
  intro x hx
  have t := TestTerm.inspects_iff.mp (List.mem_filter.mp hx).2
  have h : a = x := List.mem_singleton.mp t
  exact List.mem_singleton.mpr h.symm

theorem width (nd : L.Nodup) (p : Rat) (law : 0 ≤ p ∧ p ≤ 1) :
    Nonempty (ExposureBound L (fun _ => p) ((L.length:Rat)⁻¹) 2
      (score (terms L np f))) := by
  have two : (2:Rat) = 1 + ((1:Nat):Rat)*((1:Nat):Rat)*1*1 := by decide +kernel
  rw [two]
  refine isolated_exposure_bound L (fun _ => p) L.length 1 1 1 np
    (by decide +kernel) nd (fun _ _ => law) _ ?_ ?_ (fun a _ => separated np f nd a)
  · rw [terms,List.length_map,Nat.one_mul]
    exact List.length_filter_le ..
  · intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    constructor
    · change (L.length:Rat)⁻¹ ≤ 1/(L.length:Rat)
      rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_refl
    · exact Nat.le_refl 1

omit [DecidableEq α] in
theorem outcome (ω : α → Bool) :
    score (terms L np f) ω =
      (L.length:Rat)⁻¹ * ((L.filter ω).countP f : Rat) := by
  have e : (L.filter ω).countP f = (L.filter f).countP ω := by
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,List.filter_filter,
      List.filter_filter]
    exact congrArg List.length (List.filter_congr fun x _ => Bool.and_comm ..)
  rw [score,terms,List.map_map,e,←sum_events,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (L.length:Rat)⁻¹ * indicator (takes [(x,true)] ω) = _
  have h : takes [(x,true)] ω = ω x := by
    simp [takes,validBit]
  rw [h]

theorem average (nd : L.Nodup) (p : Rat) :
    expectation (fun _ => p) L (score (terms L np f)) =
      (L.length:Rat)⁻¹ * (p*(L.countP f:Rat)) := by
  have sum : expectation (fun _ => p) L (score (terms L np f)) =
      ((L.filter f).map fun x => expectation (fun _ => p) L (ask L.length np x).score).sum := by
    unfold score terms
    simp only [List.map_map,Function.comp_def]
    exact expectation_sum _ _ _ fun x => (ask L.length np x).score
  rw [sum, Rat.mul_comm p,← Rat.mul_assoc,Rat.mul_comm (L.length:Rat)⁻¹,Rat.mul_assoc,List.countP_eq_length_filter,←rat_sum_const]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have e : expectation (fun _ => p) L (ask L.length np x).score =
      (L.length:Rat)⁻¹ * expectation (fun _ => p) L
        (fun ω => indicator (takes [(x,true)] ω)) :=
    exp_scale _ _ _ _
  have sub : ([(x,true)].map Prod.fst) ⊆ L := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact (List.mem_filter.mp hx).1
  rw [e,joint_event _ _ _ nd (by simp) sub]
  simp [prescribedWeight]

end BHPT.PathCase.Engine.Draw
