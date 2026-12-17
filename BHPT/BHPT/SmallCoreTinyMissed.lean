module
public import BHPT.SmallCoreTinyTapeStock

@[expose] public section

/-! Fixed-host omissions for the tiny lower bound are paid only by
actual earlier original-core exclusions, using the same entered
visits and physical final degree ledger. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide TinyMeans LoadCaps BlockEligibility.PaperPressure
open Chronology (Ledger Task options)
variable {F : Family b} {p r : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
  {kind : Task F p r→ChoiceKind} {weight : Fin b→Rat}
  {positive : ∀ x,0<weight x} {price : Ledger F r→Task F p r→Fin b→Rat}

noncomputable def omission (x : Fin b) (V : Visits P mode kind weight positive price) : Rat :=
  if V.base.task.read.pool=P.poolOf x then V.base.fee.missedFee mode x else 0

theorem missing_charge (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (V : Visits P mode kind weight positive price)
    (ordinary : V.base.task.read.weight≠0→V.base.task.active=[]) :
    (make x y flag).missed V≤omission x V/poolMass (P:=P) x := by
  classical
  let t := V.base.task
  let L := V.base.before
  let N := poolMass (P:=P) x
  have N0 := poolMass_pos (P:=P) x
  have h0 : 0≤V.base.fee.missedFee mode x := by
    unfold Charge.missedFee
    split <;> first | exact V.base.fee.nonneg | decide
  have rhs : 0≤omission x V/N := by
    unfold omission
    split
    · exact Rat.mul_nonneg h0 (Rat.le_of_lt (Rat.inv_pos.mpr N0))
    · rw [Rat.div_def,Rat.zero_mul]
      exact Rat.le_refl
  unfold Reads.missed
  change (if decide (x∈options P mode L t) then 0 else (make x y flag).masked V)≤_
  by_cases done : x∈options P mode L t
  · rw [ite_eq_left (decide_eq_true done)]
    exact rhs
  · rw [ite_eq_right (by simpa using done),masked_eval]
    change siteMasked P x t.read/N≤_
    by_cases wit : P.allows t.read.guest t.read.pool x=true
    · have q := wit
      simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true,decide_eq_true_eq] at q
      by_cases zero : t.read.weight=0
      · rw [siteMasked,ite_eq_left wit,zero,Rat.div_def,Rat.zero_mul]
        exact rhs
      · have guard : LoadCaps.guard L.usage t.active t.cap=[] := by rw [ordinary zero]; rfl
        have bad : x∈L.block.coreBans t.read.guest t.original mode := by
          by_cases bad : x∈L.block.coreBans t.read.guest t.original mode
          · exact bad
          · exfalso
            apply done
            unfold options State.offered
            rw [guard,List.append_nil]
            exact mem_maskForest.mpr ⟨(t.base_condition P x).mpr wit,bad⟩
        unfold omission
        rw [ite_eq_left q.1.symm,siteMasked,ite_eq_left wit,Charge.missedFee]
        change t.read.weight/N≤ (if x∈L.block.coreBans t.read.guest t.original mode then
          t.read.weight else 0)/N
        rw [ite_eq_left bad]
        exact Rat.le_refl
    · rw [siteMasked,ite_eq_right wit,Rat.div_def,Rat.zero_mul]
      exact rhs

noncomputable def charged (x : Fin b) (A : List (Visits P mode kind weight positive price)) : List (Charge F) :=
  (A.filter (fun v => decide (v.base.task.read.pool=P.poolOf x))).map (fun v => v.base.fee)

theorem charge_sum (x : Fin b) (A : List (Visits P mode kind weight positive price)) :
    rowMass A (omission x)=rowMass (charged x A) (fun c => c.missedFee mode x) := by
  classical
  unfold charged
  rw [rowMass_map,rowMass_filter]
  apply rowMass_congr
  intro v _
  unfold omission
  by_cases h : v.base.task.read.pool=P.poolOf x <;> simp [h]

theorem charged_prefix_extension {a : Fin b} {stop : Ledger F r→Bool}
    {S : Ledger F r} {T : List (Task F p r)} {Q : Weighted.Run b T.length}
    (D : Walk P mode a stop (choosePolicy P mode kind weight positive price) S T Q)
    (tr : List (Fin b)) (live : Q.Reached tr) (x : Fin b) (c : Charge F)
    (h : c∈charged x (D.entered tr)) :
    c.before.Extends (D.realized tr).block := by
  obtain ⟨v,vh,rfl⟩ := List.mem_map.mp h
  exact D.entered_extends tr live v (List.mem_filter.mp vh).1

theorem missed_prefix (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (A : List (Visits P mode kind weight positive price))
    (ordinary : ∀ V∈A,V.base.task.read.weight≠0→V.base.task.active=[]) :
    rowMass A (make x y flag).missed≤rowMass (charged x A) (fun c => c.missedFee mode x) / poolMass (P:=P) x := by
  let n := poolMass (P:=P) x
  have h := rowMass_le A _ _ (fun V he => missing_charge x y flag V (ordinary V he))
  have e (V : Visits P mode kind weight positive price) : omission x V/n=n⁻¹*omission x V := by
    rw [Rat.div_def,Rat.mul_comm]
  rw [rowMass_congr _ _ _ (fun v _ => e v),rowMass_scale,charge_sum,Rat.mul_comm,←Rat.div_def] at h
  exact h

theorem paper_missing {a : Fin b} {stop : Ledger F r→Bool}
    {S : Ledger F r} {T : List (Task F p r)} {Q : Weighted.Run b T.length}
    (D : Walk P mode a stop (choosePolicy P mode kind weight positive price) S T Q)
    (tr : List (Fin b)) (live : Q.Reached tr) (x y : Fin b) (flag : Fin p→Fin b→Bool)
    (ordinary : ∀ t∈T,t.read.weight≠0→t.active=[])
    (R U : Nat) (large : 1000000≤R) (micro : 1000*R^100*U≤P.poolSize (P.poolOf x))
    (guestMass : ∀ i,rowMass (charged x (D.entered tr)) (fun c => c.guestFee i)≤2)
    (predecessorMass : ∀ y,rowMass (charged x (D.entered tr)) (fun c => c.predecessorFee y)≤(K R:Rat))
    (guest : ∀ j,((D.realized tr).block.occupied j).length≤U)
    (resident : ((D.realized tr).block.usersOf x).length≤K R*U)
    (owners : ∀ O,mode=.owners O→(∀ j,(ownedBy O j).length≤2000) ∧ ∀ a,(O a).length≤8)
    (degree : (D.realized tr).block.used.degree x≤K R*U) :
    rowMass (D.entered tr) (make x y flag).missed≤1/(1000*(R:Rat)^40) := by
  have h := missed_prefix x y flag (D.entered tr) (fun V vh => ordinary _ (D.actual_task tr live V vh))
  have c := Charge.paper_fixed_host (charged x (D.entered tr)) (D.realized tr).block mode x
    (charged_prefix_extension D tr live x) R U _ large micro 1 (by decide)
    (by simpa using guestMass) (by simpa only [Rat.mul_one] using predecessorMass) guest resident owners degree
  refine Rat.le_trans h ?_
  have q0 := poolMass_pos (P:=P) x
  apply Rat.le_of_mul_le_mul_right _ q0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  simpa only [Rat.one_mul,poolMass,Rat.div_def,Rat.mul_comm] using c

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
