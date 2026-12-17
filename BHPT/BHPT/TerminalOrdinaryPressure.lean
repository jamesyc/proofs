module
public import BHPT.TerminalOrdinaryEnroll

@[expose] public section

/-! One physical degree loss for the entire column, using the true
captured mass.  The omission charge does not scale with guest count. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat}
variable (B : BulkBoard R v c) {C h n d b t cap : Nat} {u η e : Rat}

def degreeTicket := B.floor⁻¹*(B.floor⁻¹*B.amp^1)

noncomputable def degreeCost (e : Rat) (cap : Nat) (y : Fin v) : Rat :=
  ((List.finRange g).map fun i => B.debit (B.degreeReport i y) e).sum +
  B.degreeTicket*((2*cap:Nat):Rat)

theorem debt_le (thin : B.Sparse) (cost : D.Costed w v limit)
    (dom : D.Recrop U) (mask : U.SmallCapture B.radius cap B.label)
    (e : Rat) (y : Fin v) : B.incidentDebt e y ≤ B.degreeCost e cap y := by
  have nonneg : 0≤B.degreeTicket := by
    have p := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
    exact Rat.mul_nonneg p (Rat.mul_nonneg p (Rat.pow_nonneg
      (Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant)))
  have h := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (B.loss_column thin cost dom mask y)) nonneg
  rw [PinColor.cast_sum_nat,List.map_map,←rat_sum_map_scale] at h
  unfold incidentDebt degreeCost
  rw [rat_sum_map_add]
  exact (show ∀ a b c : Rat, b ≤ c → a+b ≤ a+c by intros; grind) _ _ _ h

noncomputable def degreeFloor (e η : Rat) (cap : Nat) (y : Fin v) : Rat :=
  (B.contacts y:Rat)+(B.incidentPlan y-B.degreeCost e cap y)/(v:Rat)-η*(v:Rat)

theorem pay_with_degrees {keep : NativePort v g→Bool}
    (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (tests : List (BulkWatch B.job)) (base : B.Ready B.noChanges C h n d b t u η tests)
    (order : 2≤v) (power : 1≤d) (rate : ((K+1:Nat):Rat)≤u)
    (size : bulkPaidCutoff K c (d+1) C h B.amp B.floor B.ε B.μ u η≤v)
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀i,(F i).order≤v)
    (slots : ∀i y,(B.census i y _ B.plain_coeffs).Banked e)
    (pairs : ∀i y z,y≠z→(B.inner i y z).Banked e)
    (singleBudget : ∀i y,B.room e i y≤(v:Rat))
    (edgeBudget : ∀f,B.balance f (B.paired e f)≤(v:Rat)^2)
    (thin : B.Sparse) (dom : D.Recrop U) (mask : U.SmallCapture B.radius cap B.label)
    (credit : ∀i y,(B.degreeReport i y).Banked e) :
    ∃ Q : B.Built B.noChanges keep tests η, ∀y,
      B.degreeFloor e η cap y ≤
        (count ((R.pay Q.paid).choices.flatMap AtomChoice.edges) (fun f => backupTouches f y):Rat) := by
  obtain ⟨Q⟩ := B.complete_plain bits _ (B.enroll_degrees tests base order power rate size)
    early cost within slots pairs singleBudget edgeBudget
  obtain ⟨P,hP⟩ := Q.forget_degrees
  refine ⟨P,?_⟩
  intro y
  rw [hP]
  have m := (Q.degree_signed early cost within y (fun i => credit i y) (B.degree_mem tests y)).1
  have h := B.debt_le thin cost dom mask e y
  have pos := Rat.natCast_pos.mpr base.pos
  apply Rat.le_of_mul_le_mul_right _ pos
  unfold degreeFloor
  have k := Rat.div_mul_cancel (a:=B.incidentPlan y-B.degreeCost e cap y) (Rat.ne_of_gt pos)
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
