module
public import BHPT.PathCaseMultiplicityGoodRound
public import BHPT.NibbleCalibratedRun

@[expose] public section

/-! A quantitative receipt from the original calibrated-round tests.
Every outcome counted as good advances the original invariants on
that same tape, not on a witness selected afterwards. -/
namespace BHPT.Nibble
open Coins Binary
variable {v m : Nat} {G : Hypergraph v m}

theorem round_passes (S : State G) (p : Address v m→Rat)
    {B : Nat} {R₀ R₁ : Rat} (T : List (RoundWatch G B R₀ R₁))
    (ω : Address v m→Bool) (good : roundFail S p T ω=false) :
    ∀ t∈T,-watchSlack t<watchScore S t ω-expectation p (addresses v m) (watchScore S t) ∧
      watchScore S t ω-expectation p (addresses v m) (watchScore S t)<watchSlack t := by
  unfold roundFail at good
  intro t ht
  let tags := T.flatMap fun t=>[(t,true),(t,false)]
  let F := fun (z : RoundWatch G B R₀ R₁×Bool) =>
    decide (watchSlack z.1≤signed z.2 (watchScore S z.1) ω-
      expectation p (addresses v m) (signed z.2 (watchScore S z.1)))
  change tags.any F=false at good
  have q : ∀ z∈tags,¬F z := List.any_eq_false.mp good
  have pass (b : Bool) : F (t,b)=false :=
    Bool.eq_false_iff.mpr (q (t,b) (List.mem_flatMap.mpr ⟨t,ht,by cases b <;> simp⟩))
  have u := pass true
  have d := pass false
  change decide (watchSlack t≤watchScore S t ω-expectation p (addresses v m) (watchScore S t))=false at u
  change decide (watchSlack t≤-watchScore S t ω-expectation p (addresses v m) (fun ω=>-watchScore S t ω))=false at d
  rw [exp_neg] at d
  have a := Rat.not_le.mp (decide_eq_false_iff_not.mp u)
  have b := Rat.not_le.mp (decide_eq_false_iff_not.mp d)
  exact ⟨by grind,a⟩

theorem calibrated_round_failure (S : State G) (B N K : Nat)
    (B1 : 1≤B) (N2 : 2≤N) (rank : ∀ e,(G.support e).length=B)
    (s : Rat) (s0 : 0<s) (s1 : s≤1)
    (Rows : List (TrackedRow v m)) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (rNoise uNoise tNoise rBias tBias : Rat)
    (A : AtRound S B s ι Rows L T U N K rNoise uNoise tNoise rBias tBias) :
    let p := roundLaw S A.mark s
    expectation p (addresses v m) (fun ω=>indicator (roundFail S p A.watch.watches ω)) ≤ 1/(N:Rat) := by
  have one : 0≤1-s := by grind
  exact round_fail_probability S _ (calibrated_law S A.mark s s0 A.legal A.cap) B B1
    (fun e=>Nat.le_of_eq (rank e)) _ _ (Rat.mul_nonneg (by decide) one) one
    (fun x=>calibrated_read_rate S A.mark s x s0 A.legal A.dead A.cap)
    A.cap A.dead N K N2 A.watch.watches A.watch.watches_size A.watch.watches_cost

theorem calibrated_round_receipt (S : State G) (B N K j : Nat)
    (s : Rat) (s0 : 0<s) (s1 : s≤1)
    (Rows : List (TrackedRow v m)) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (rNoise uNoise tNoise rBias tBias : Rat) (e0 : 0≤rNoise+rBias)
    (A : AtRound S B s ι Rows L T U N K rNoise uNoise tNoise rBias tBias)
    (prior : RowsStable S Rows s B j (rNoise+rBias))
    (ω : Address v m→Bool) (pass : roundFail S (roundLaw S A.mark s) A.watch.watches ω=false) :
    let S' := step S (rawRound ω).1 (rawRound ω).2
    RowsStable S' Rows s B (j+1) (rNoise+rBias) ∧
    (∀ i∈L, (activeOn S' (U i):Rat)≤s*(activeOn S (U i):Rat)+uNoise ∧
      Box (referenceTest (freezeTest S' (T i))-referenceTest (freezeTest S (T i))) (tNoise+tBias)) := by
  have paid := whole_round_on_tape S B N K s s0 A.mark A.legal A.cap Rows L T U
    rNoise uNoise tNoise rBias tBias A.watch A.predict A.drift ω (round_passes S _ _ ω pass)
  refine ⟨?_,paid.2⟩
  intro r hr
  exact stock_row_next S r.1 r.2 s B j (rNoise+rBias) s0 s1 e0
    (prior r hr) ω (paid.1 r hr)

end BHPT.Nibble
