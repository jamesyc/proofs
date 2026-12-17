module
public import BHPT.SmallCoreAssistedSmallLayout
public import BHPT.SmallCorePeeledLedger

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {C : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))} {b K : Nat}

private theorem cost_zero {w : Nat} (L : List (Edge w)) (W : List (Fin w))
    (outside : ∀ e∈L,e.low∉W ∧ e.high∉W) : mass L (qCost W)=0 := by
  unfold mass
  rw [show L.map (qCost W)=L.map (fun _=>0) by
    apply List.map_congr_left
    intro e he
    have h := outside e he
    simp [qCost,h.1,h.2]]
  exact (mass_const L 0).trans (Nat.zero_mul _)

private theorem cost_at_most_two {w : Nat} (L : List (Edge w)) (W : List (Fin w)) :
    mass L (qCost W)≤2*L.length := by
  have a := DegreeLedger.sum_map_le L (qCost W) (fun _ => 2) (fun e _ => by
    by_cases l : e.low∈W <;> by_cases r : e.high∈W <;> simp [qCost,l,r])
  change mass L (qCost W)≤mass L (fun _=>2) at a
  simpa only [mass_const] using a

set_option maxHeartbeats 700000 in
/-- The guarded small remainder and post-peel donor jobs debit the
same universe in chronological order. The incoming peel meter has
already reserved all exceptional guests, not an independent quota
for each half of the construction. -/
theorem small_peel_meter
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (rate : Z.PeelRates)
    (seed : Z.PeelMeter rate S.removed E [])
    (A : Z.SmallPanelReceipt C b K)
    (bcap : b=rate.coreCap) (dTh : rate.degreeThreshold=Z.restLabels.length/10)
    (original : E.Perm S₀)
    (named : A.E.Perm (S₀++A.checked.dates.flatMap bill))
    (support : ∀ e∈A.checked.dates.flatMap bill,onPanel (Z.exceptionPassive++C++Z.restLabels) e)
    (degree : ∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++A.E) Z.restLabels y).length≤
      Z.restLabels.length/10+b)
    (load : ∀ y,forestLoad (A.checked.newTipCharge A.params) y≤rate.leafThreshold+rate.leafCap/2)
    (used : mass (A.checked.newTipCharge A.params) Prod.snd≤C.length*rate.leafCap)
    (futureDegree : Z.restLabels.length*width n R+Z.exceptionActive.length*(2*(rate.coreCap+1))≤
       rate.degreeThreshold*rate.degreeAllowance)
    (futureLeaves : Z.exceptionActive.length*rate.leafCap≤rate.leafThreshold*rate.leafAllowance)
    (cores : A.checked.newCore.length≤C.length*b)
    (starSupport : ∀ e∈A.last.ledger.physical.paid,onPanel (Z.exceptionPassive++C) e)
    (firstStar : A.first.ledger.physical.paid=[]) :
    Nonempty (Z.PeelMeter rate S.removed A.E (A.checked.newTipCharge A.params)) := by
  let W := Z.restLabels
  have nd := List.nodup_append.mp Z.exception_separate
  have sep (y) (yw : y∈W) (h : y∈Z.exceptionPassive++C) : False := by
    have g : y∈Z.exceptionActive++Z.exceptionPassive := (List.mem_append.mp h).elim (List.mem_append_right _)
      (fun h => List.mem_append_left _ (S.remain h))
    exact nd.2.2 y g y yw rfl
  have zeroPeel : mass S₀ (qCost W)=0 := cost_zero S₀ W (fun e he => by
    have p := (S.debit_spec nd.1 e).mp he
    exact ⟨fun h => nd.2.2 _ p.1 _ h rfl,fun h => nd.2.2 _ p.2.1 _ h rfl⟩)
  have zeroStar : mass A.last.ledger.physical.paid (qCost W)=0 :=
    cost_zero _ _ (fun e he => ⟨fun h => sep _ h (starSupport e he).1,fun h => sep _ h (starSupport e he).2⟩)
  have transfer := A.checked.dates_invoice
  rw [firstStar,List.nil_append] at transfer
  have all : S.removed.length+C.length=Z.exceptionActive.length := S.future_count (List.nodup_append.mp nd.1).1
  have exactCharges :
      mass (Z.internalDebits++A.E) (qCost W)=mass Z.internalDebits (qCost W)+mass A.checked.newCore (qCost W) := by
    rw [mass_append_exact]
    have billA := (named.map (qCost W)).sum_nat
    have billC := (transfer.map (qCost W)).sum_nat
    change mass A.E (qCost W)=mass (S₀++A.checked.dates.flatMap bill) (qCost W) at billA
    change mass (A.checked.dates.flatMap bill) (qCost W)=
      mass (A.checked.newCore++A.last.ledger.physical.paid) (qCost W) at billC
    rw [billA,mass_append_exact,zeroPeel,Nat.zero_add,billC,mass_append_exact,zeroStar]
    simp only [Nat.add_zero]
  have available (x) (hx : x∈S.removed) (y) (hy : y∈W) :
      (debitForest Z.hostGraph (Z.internalDebits++A.E)).Adj x y := by
    have rem : x∉C := by
      have nice := List.nodup_append.mp
        ((S.removed_partition (List.nodup_append.mp nd.1).1).nodup_iff.mpr (List.nodup_append.mp nd.1).1)
      exact fun h => nice.2.2 x hx x h rfl
    have whereX := S.removed_original hx
    have outside : x∉Z.exceptionPassive++C++W := by
      simp only [List.mem_append]
      exact fun h => h.elim
        (fun h => h.elim (fun h => (List.nodup_append.mp nd.1).2.2 x whereX x h rfl) rem)
        (fun h => nd.2.2 x (List.mem_append_left _ whereX) x h rfl)
    obtain ⟨e,em,ends⟩ := seed.available x hx y hy
    have a := mem_debitForest.mp em
    refine ⟨e,mem_debitForest.mpr ⟨a.1,?_⟩,ends⟩
    intro seen
    rcases List.mem_append.mp seen with initial|seen
    · exact a.2 (List.mem_append_left _ initial)
    rcases List.mem_append.mp (named.mem_iff.mp seen) with earlier|new
    · exact a.2 (List.mem_append_right _ (original.mem_iff.mpr earlier))
    · have bad := support e new
      exact outside (ends.elim (fun h => h.1.symm ▸ bad.1) (fun h => h.1.symm ▸ bad.2))
  refine ⟨⟨A.run,available,?_ ,load,?_,?_⟩⟩
  · intro y yw
    rw [dTh,←bcap]
    exact Nat.le_trans (degree y yw) (by omega)
  · rw [exactCharges]
    have coreCap : mass A.checked.newCore (qCost W)≤C.length*(2*(rate.coreCap+1)) := by
      have z := Nat.le_trans (cost_at_most_two _ W) (Nat.mul_le_mul_left 2 cores)
      have bp : 2*b≤2*(rate.coreCap+1) := by omega
      have e : 2*(C.length*b)=C.length*(2*b) := by ac_rfl
      exact Nat.le_trans z (e ▸ (Nat.mul_le_mul_left C.length bp))
    refine Nat.le_trans ?_ futureDegree
    rw [←all,Nat.add_mul]
    have b := Nat.add_le_add Z.internal_rest_total coreCap
    have h := Nat.add_le_add_right b (S.removed.length*(2*(rate.coreCap+1)))
    simpa only [W,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  · rw [←all,Nat.add_mul] at futureLeaves
    omega

end BHPT.SmallCore.Regular.Layout
