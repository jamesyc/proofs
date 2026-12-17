module
public import BHPT.AtomBulkFinishScoreLedger

@[expose] public section

/-! # The pre-repair prediction is exactly the one-host cylinder sum -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern Decomp AtomDecomposition
variable {v g c j K : Nat} {S : Fin j→AtomTemplate v g}
    {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

namespace BulkMenu
variable {A : AtomTemplate v g} {P : BulkPaint v g c} (J : BulkMenu A P)
    (st : BulkStatus v g) (σ : BulkTape v g c)

theorem apply_scale (b : Rat) (f : AtomRealization A→Rat) :
    J.applyTo st σ (fun R => b*f R)=b*J.applyTo st σ f := by
  rw [applyTo,applyTo,←rat_sum_map_scale]
  exact congrArg List.sum (List.map_congr_left fun R _ =>
    (show ∀ r s t : Rat, r*(s*t)=s*(r*t) by intros;grind) _ _ _)

theorem tally (x : Fin A.free) (w : Fin v→Rat) :
    J.applyTo st σ (fun R => w (R.atFree x)) =
      ((List.finRange v).map fun y => w y*J.role st σ x y).sum := by
  have h (R : AtomRealization A) :
      w (R.atFree x)=((List.finRange v).map fun y =>
        w y*indicator (fits (single A.free x.val y) R.tuple)).sum := by
    symm
    apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange (R.atFree x)) w)
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [realization_slot_word,indicator]
    by_cases k : y=R.atFree x
    · rw [k];simp only [decide_true,ite_true,Rat.mul_one]
    simp only [k,Ne.symm k,decide_false,ite_false,Bool.false_eq_true,Rat.mul_zero]
  rw [funext h,J.apply_sum st σ _ (fun y R =>
    w y*indicator (fits (single A.free x.val y) R.tuple))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [J.apply_scale,J.apply_pattern]
  rfl

end BulkMenu

theorem BulkProgram.scored_prediction {P : BulkPaint v g c} (A : BulkProgram S P)
    (st : BulkStatus v g) (σ : BulkTape v g c) (L : Stripe v g)
    (q : ScoreTable S) (support : L.holds q) :
    (scored L q).mean (A.live st σ) (A.normalized st σ)=
      ((List.finRange j).map fun a => ((List.finRange v).map fun y =>
        ((List.finRange (S a).free).map fun x => q a x y*(A.menu a).role st σ x y).sum).sum).sum := by
  change A.observed st σ (scored L q).perTuple=_
  rw [A.over_jobs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have term : (fun R : AtomRealization (S a) => (scored L q).perTuple ⟨a,R⟩)=
      (fun R => ((List.finRange (S a).free).map fun x => q a x (R.atFree x)).sum) :=
    funext (fun R => scored_tuple L q support ⟨a,R⟩)
  rw [term,(A.menu a).apply_sum st σ _ (fun x R => q a x (R.atFree x)),rat_sum_map_swap]
  exact congrArg List.sum (List.map_congr_left (fun x _ => (A.menu a).tally st σ x (q a x)))

end BHPT.AtomPrep.PinMerge
