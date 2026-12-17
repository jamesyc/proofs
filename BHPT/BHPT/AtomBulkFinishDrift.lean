module
public import BHPT.AtomBulkFinishRails

@[expose] public section

/-! # Paying the entire conditional means on the realized run
The only large-width terms appear at the actually billed original
sources.  Powers of the job cutoff are not multiplied into the
normalized sum of the means. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(D i).newOrder.length}

variable {r d pair cap b : Nat} {P : NativeAnchorPaint v g c}

namespace BulkReport
variable (T : BulkReport B i) (early : B.Earlier) (pay : T.factor≠0)
    (base : B.NewBase P i) (cost : D.Costed w v limit) (dom : D.Recrop U)
    (e0 : 0≤err) (path : B.Rails r pair cap b d i)
    (quotes : B.AllRows P r d i p err)
    (names : B.label=Z.cur.label)

include early pay base cost dom e0 path quotes names
theorem accumulate (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : B.Posted P pair cap b M) (hit : M.Reaches Z tr) :
    Box (T.pulse.compensator M tr)
      (((scheduledWeights D (atOne i (U.tariff [])) W).sum:Rat)*err) := by
  induction M generalizing tr with
  | finish A _ =>
    change Box 0 (((0:Nat):Rat)*err)
    rw [Rat.natCast_ofNat,Rat.zero_mul]
    exact ⟨by decide,by decide⟩
  | draw A j W hj row next ih =>
    cases tr with
    | nil => exact False.elim hit
    | cons u t =>
      have pos : 0<row.mass u := hit.choose
      have rest := ih u pos (A.cur.todo_balance_step good j bal (row.paid u pos).val)
        (ok.2.2 u pos) (hit.choose_spec)
      rw [BulkPulse.compensator,dite_eq_left pos,
        A.cur.scheduled_weights_step _ j W bal hj,List.sum_cons,Rat.natCast_add,Rat.add_mul]
      refine Box.add ?_ rest
      by_cases same : j=i
      · subst j
        rw [atOne,ite_eq_left (Eq.refl i)]
        obtain ⟨old,guard⟩ := path.support good ok.1 hj
        have tags := ok.2.1.1
        have mass := row.bounds
        rw [tags] at mass
        have h := quotes _ (BulkBoard.two i A good hj) old _ guard mass
        exact T.at_current early path.radius pay base cost dom
          (.draw A i W hj row next) hit names row tags old e0 h
      have eq : T.pulse.entry A j = (fun _ => 0) := by
        funext
        rw [BulkPulse.entry,ite_eq_right same]
      rw [eq,rowMean,reveal_average_const,atOne,ite_eq_right same,Rat.natCast_ofNat,Rat.zero_mul]
      exact ⟨by decide,by decide⟩

theorem drift (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : B.Posted P pair cap b M) (hit : M.Reaches Z tr)
    (ready : U.Ready L w v exp price C) :
    Box (T.pulse.compensator M tr/(v:Rat)) (6*err) := by
  let G := atOne i (U.tariff [])
  have fit := BulkCard.fixed ready i
  have spent : (scheduledWeights D G W).sum≤6*v :=
    Nat.le_trans (BulkPulse.scheduled_total M bal dom G) fit.sum
  have paid := AtomDecomposition.divide_price fit.unit_pos
      (show (scheduledWeights D G W).sum*1≤6*v by rw [Nat.mul_one]; exact spent) e0
  rw [Rat.natCast_ofNat,Rat.mul_one,Rat.natCast_ofNat] at paid
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr fit.unit_pos))
  have virt : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  rw [Rat.div_def]
  apply ((T.accumulate early pay base cost dom e0 path quotes names M bal ok hit).mul virt).weaken
  rw [Rat.mul_assoc,←Rat.div_def]
  exact paid

end BulkReport
end BHPT.AtomPrep.PinMerge
