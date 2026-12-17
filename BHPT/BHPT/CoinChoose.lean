module
public import BHPT.CoinEvent
public import BHPT.CoinTests
public import BHPT.NibblePairCharge

@[expose] public section

namespace BHPT.Coins

variable {α β : Type} [DecidableEq α]

def signed (b : Bool) (f : (α→Bool)→Rat) (ω : α→Bool) : Rat := if b then f ω else -f ω

theorem exp_neg (p : α→Rat) (L : List α) (f : (α→Bool)→Rat) :
    expectation p L (fun ω => -f ω) = -expectation p L f := by
  have h : (fun ω => -f ω)=(fun ω => (-1)*f ω) := funext (fun ω => by grind)
  rw [h,exp_scale]
  grind

theorem sum_signed_labels (T : List β) (f : β→Bool→Rat) :
    ((T.flatMap fun t => [(t,true),(t,false)]).map fun z => f z.1 z.2).sum =
      (T.map fun t => f t true+f t false).sum := by
  induction T with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,ih]
    grind

/-- Different tests may use different reveal orders; a common sample
exists when the sum of their two-sided unconditional costs is below one. -/
theorem choose_two_sided (p : α→Rat) (L : List α) (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (T : List β) (f : β→(α→Bool)→Rat) (δ : β→Rat) (ε : β→Bool→Rat)
    (tail : ∀ t∈T, ∀ s,
      expectation p L (upperEvent (signed s (f t)) (expectation p L (signed s (f t))) (δ t))≤ε t s)
    (budget : (T.map fun t => ε t true+ε t false).sum<1) :
    ∃ ω∈outcomes L,∀ t∈T, -δ t<f t ω-expectation p L (f t) ∧
      f t ω-expectation p L (f t)<δ t := by
  let Tags := T.flatMap fun t => [(t,true),(t,false)]
  let bad (z : β × Bool) (ω : α → Bool) : Bool :=
    decide (δ z.1≤signed z.2 (f z.1) ω-expectation p L (signed z.2 (f z.1)))
  have tails z (hz : z∈Tags) : expectation p L (fun ω => indicator (bad z ω))≤ε z.1 z.2 := by
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact tail t ht _
  have all := rat_sum_map_le Tags _ _ tails
  change _ ≤ ((T.flatMap fun t => [(t,true),(t,false)]).map fun z => ε z.1 z.2).sum at all
  rw [sum_signed_labels] at all
  have lt : (Tags.map fun z => expectation p L (fun ω => indicator (bad z ω))).sum<1 := by grind
  obtain ⟨ω,hω,good⟩ := simultaneously p L law Tags bad lt
  refine ⟨ω,hω,?_⟩
  intro t ht
  have a : (t,true)∈Tags := List.mem_flatMap.mpr ⟨t,ht,by simp⟩
  have b : (t,false)∈Tags := List.mem_flatMap.mpr ⟨t,ht,by simp⟩
  have u := good _ a
  have v := good _ b
  change decide (δ t≤f t ω-expectation p L (f t))=false at u
  change decide (δ t≤-f t ω-expectation p L (fun ω => -f t ω))=false at v
  have hu := Rat.not_le.mp (decide_eq_false_iff_not.mp u)
  rw [exp_neg] at v
  have hv := Rat.not_le.mp (decide_eq_false_iff_not.mp v)
  exact ⟨by grind,hu⟩

end BHPT.Coins
