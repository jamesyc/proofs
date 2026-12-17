module
public import BHPT.SolMarkedRowTransfer

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c) (y z : Fin v)

theorem registered_marked_mean (p q : Rat) (keep : P.keepRate=shoreKeep p q) (away : z≠y) :
    let C := J.registeredMarkPin O D₀ degree tag y z
    expectation P.keepRate (allNativePorts v g) (scoreOf (C.outer P)) = (1-q)*C.column.Estimate P := by
  intro C
  let Q := allNativePorts v g
  have scored (k : BulkKeep v g) :
      scoreOf (C.outer P) k = ((List.finRange C.column.count).map fun i=>
        C.column.coeff i*((BulkWire.early P (BulkWinner.wire (A.hub.get i) y tag)).eval k*
          indicator (!(k (guestSlotPort (A.hub.get i).guest z))))).sum := by
    rw [C.outer_point P k,BulkColumn.early,BulkColumn.score]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (if k (guestSlotPort (A.hub.get i).guest z) then 0 else C.column.coeff i)*
      ((BulkWire.early P (BulkWinner.wire (A.hub.get i) y tag)).eval k*1)=_
    cases k (guestSlotPort (A.hub.get i).guest z) <;>
      simp [indicator,Rat.zero_mul,Rat.mul_zero,Rat.mul_one]
  rw [funext scored,expectation_sum,BulkColumn.Estimate,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [exp_scale,BulkWinner.protected_other_mean P p q keep _ y z away tag]
  change C.column.coeff i*(BulkWire.prediction P (BulkWinner.wire (A.hub.get i) y tag)*(1-q))=
    (1-q)*(C.column.coeff i*(BulkWire.prediction P (BulkWinner.wire (A.hub.get i) y tag)*1))
  grind

theorem paid_marked_observation (M : BulkSelection O) (d : Nat)
    (p q : Rat) (keep : P.keepRate=shoreKeep p q) (away : z≠y)
    (s lo e δ : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds) :
    let C := J.registeredMarkPin O D₀ degree tag y z
    GoodRead (allNativePorts v g) P.keepRate δ M.k (C.outer P) →
    GoodRead (planAddresses (bulkPlanSize P M.k) P.rounds) (planProb s) δ M.ω (C.middle P d M.k) →
    GoodRead (colorTapeAddresses P.stock (allNativePorts v g)) (colorTapeProb P.stock) δ M.σ
      (C.late P d M.k M.ω) →
    Box (scoreOf ((((J.markedPinPrice O M.k z).column O.order O.unique D₀ degree tag y)).late P d M.k M.ω) M.σ-
      (1-q)*C.column.Estimate P) (3*δ+C.column.cost P*e) := by
  intro C a b c
  have far : C.column.Far (rosterHome A.hub) (4*(P.rounds*(d+1))+2) :=
    (J.markedPinPrice O (fun _=>false) z).far O.order O.unique D₀ degree tag y _
  have h := C.transfer P d M.k (rosterHome A.hub) O.named far s lo e δ s0 s1 lo0 low e0 gain
    M.ω M.σ a b c
  rw [J.registered_marked_is_actual O D₀ degree tag y z d M.k M.ω M.σ,
    J.registered_marked_mean O D₀ degree tag y z p q keep away] at h
  exact h

end BHPT.AtomPrep.AtomDecomposition.TipBook
