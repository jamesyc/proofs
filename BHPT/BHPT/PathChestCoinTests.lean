module
public import BHPT.PathChestSideCoins

@[expose] public section

/-! Exact, simultaneous fair-orientation statistics. A candidate
label contributes the normalized indicator of all its prescribed
directions. The normalization cancels in the final Nat statement. -/

namespace BHPT.PathCase
open Coins Nibble TerminalMoments
variable {b j : Nat}

def fairBit {α : Type} (_ : α) : Rat := 1/2

theorem fair_ok {α : Type} (a : α) : 0 ≤ fairBit a ∧ fairBit a ≤ 1 := by
  change (0:Rat) ≤ 1/2 ∧ (1:Rat)/2 ≤ 1
  decide +kernel

theorem fair_mass {α : Type} (W : List (α × Bool)) :
    ((2^W.length : Nat):Rat) *
    (W.map fun z => prescribedWeight (fairBit z.1) (some z.2)).prod = 1 := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have t : prescribedWeight (fairBit a.1) (some a.2) = 1/2 := by
      unfold fairBit
      cases a.2 <;> decide +kernel
    rw [List.map_cons,List.prod_cons,t,List.length_cons,Nat.pow_succ,Rat.natCast_mul]
    have half : ((2:Nat):Rat) * (1/2) = 1 := by decide +kernel
    rw [Rat.mul_assoc,← Rat.mul_assoc ((2:Nat):Rat),half,Rat.one_mul]
    exact ih

theorem sum_events {α : Type} (L : List α) (p : α → Bool) :
    (L.map fun x => indicator (p x)).sum = (L.countP p : Rat) := by
  rw [List.countP_eq_length_filter]
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases h : p a <;> simp [indicator,Rat.natCast_add,Rat.add_comm,Rat.add_zero]

namespace SideProbe
variable (T : SideProbe b)

private theorem normGood (m : Nat) : 0 ≤ (m:Rat)⁻¹ := by
  cases m with
  | zero => decide +kernel
  | succ n => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos n)))

def term (z : Fin b) : TestTerm (SideCoin b) :=
  ⟨T.wishes z,(b:Rat)⁻¹,normGood b⟩

variable (C : Chest b j)

def terms := (T.alive C).map T.term

theorem separated (a : SideCoin b) :
    ((T.terms C).filter (fun t => t.inspects a)).length ≤ 1 := by
  rw [terms,List.filter_map,List.length_map]
  let g := fun z => (T.term z).inspects a
  let L := (T.alive C).filter g
  have nd : L.Nodup := ((List.nodup_finRange b).filter _).filter _
  have uniq (z w : Fin b) (hz : z ∈ L) (hw : w ∈ L) : z = w :=
    T.wishes_unique C (List.mem_filter.mp hz).1 (a := a)
      (TestTerm.inspects_iff.mp (List.mem_filter.mp hz).2)
      (TestTerm.inspects_iff.mp (List.mem_filter.mp hw).2)
  change L.length ≤ 1
  cases e : L with
  | nil => simp
  | cons z l =>
    have hs : L ⊆ [z] := fun w hw =>
      List.mem_singleton.mpr (uniq _ _ hw (by rw [e]; simp))
    rw [← e]
    exact nd.length_le_of_subset hs

theorem width (b0 : 0 < b) (k : Nat) (small : T.poles.length ≤ k) :
    Nonempty (ExposureBound (SideCoin.table C) fairBit ((b:Rat)⁻¹)
      (1+(k:Rat)*1*1*1) (score (T.terms C))) := by
  refine isolated_exposure_bound _ _ b k 1 1 b0 (by decide +kernel) (SideCoin.nd C)
    (fun a _ => fair_ok a) _ ?_ ?_ (fun a _ => T.separated C a)
  · simpa only [terms,List.length_map,Nat.one_mul] using T.raw_bound C
  · intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    constructor
    · change (b:Rat)⁻¹ ≤ 1/(b:Rat)
      rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_refl
    · simpa only [term,wishes,List.length_map] using small

theorem score_hits (ω : SideCoin b → Bool) :
    score (T.terms C) ω = (b:Rat)⁻¹ * (T.hits (SideCoin.sample C ω) : Rat) := by
  have f : ((T.alive C).filter (T.after (SideCoin.sample C ω))) =
      (List.finRange b).filter (T.after (SideCoin.sample C ω)) := by
    rw [alive,List.filter_filter]
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, survivors (SideCoin.actual C ω) h⟩⟩
  rw [score,terms,List.map_map,hits,List.countP_eq_length_filter,← f,
      ← List.countP_eq_length_filter,← sum_events,← rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  change (b:Rat)⁻¹ * indicator (takes (T.wishes z) ω) = _
  rw [T.takes_iff C hz]

theorem mean_hits (b0 : 0 < b) :
    ((2^T.poles.length : Nat):Rat) * (b:Rat) *
        expectation fairBit (SideCoin.table C) (score (T.terms C)) = (T.raw C : Rat) := by
  let L := SideCoin.table C
  have sum : expectation fairBit L (score (T.terms C)) =
      ((T.alive C).map fun z => expectation fairBit L (T.term z).score).sum := by
    unfold score terms
    simp only [List.map_map,Function.comp_def]
    exact expectation_sum _ _ _ fun z => (T.term z).score
  rw [sum, ← rat_sum_map_scale, ← T.raw_length C, ← Rat.mul_one ((T.alive C).length:Rat),
    ← rat_sum_const]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have eq : expectation fairBit L (T.term z).score =
      (b:Rat)⁻¹ * expectation fairBit L (fun ω => indicator (takes (T.wishes z) ω)) :=
    exp_scale _ _ _ _
  rw [eq,joint_event _ _ _ (SideCoin.nd C) (T.wishes_nd z) (T.wishes_sub C hz),
    Rat.mul_assoc,← Rat.mul_assoc (b:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr b0)),
    Rat.one_mul]
  simpa only [wishes,List.length_map] using fair_mass (T.wishes z)

end SideProbe
end BHPT.PathCase
