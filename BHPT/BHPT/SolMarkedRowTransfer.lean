module
public import BHPT.SolMarkedPinObservation

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.ProtectedBulkColumn
open Coins Nibble PinColor Binary
variable {v g c : Nat} (C : ProtectedBulkColumn v g c) (P : BulkPaint v g c)

def afterKeep (k : BulkKeep v g) : BulkColumn v g c :=
  { C.column with
    coeff := fun i => if k (C.mark i) then 0 else C.column.coeff i
    small := fun i => by
      split
      · exact ⟨by have h := C.column.cap0; grind,C.column.cap0⟩
      · exact C.column.small i }

theorem outer_point (k : BulkKeep v g) :
    scoreOf (C.outer P) k=scoreOf ((C.afterKeep k).early P) k := by
  unfold outer BulkColumn.early
  rw [BulkColumn.score]
  unfold scoreOf
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (if k (C.mark i) then 0 else C.column.coeff i*
    productValue ((C.column.wires i).map (BulkWire.early P)) k) =
    (if k (C.mark i) then 0 else C.column.coeff i)*
    productValue ((C.column.wires i).map (BulkWire.early P)) k
  split <;> simp [Rat.zero_mul]

theorem middle_score (d : Nat) (k : BulkKeep v g) :
    scoreOf (C.middle P d k)=scoreOf ((C.afterKeep k).middle P d k) := by
  funext ω
  unfold middle BulkColumn.middle
  rw [BulkColumn.score]
  unfold scoreOf
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (if k (C.mark i) then 0 else C.column.coeff i*
    productValue ((C.column.wires i).map (BulkWire.middle P d k)) ω) =
    (if k (C.mark i) then 0 else C.column.coeff i)*
    productValue ((C.column.wires i).map (BulkWire.middle P d k)) ω
  split <;> simp [Rat.zero_mul]

theorem late_score (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) :
    scoreOf (C.late P d k ω)=scoreOf ((C.afterKeep k).late P d k ω) := by
  funext σ
  unfold late BulkColumn.late
  rw [BulkColumn.score]
  unfold scoreOf
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (if k (C.mark i) then 0 else C.column.coeff i*
    productValue ((C.column.wires i).map (BulkWire.late P d k ω)) σ) =
    (if k (C.mark i) then 0 else C.column.coeff i)*
    productValue ((C.column.wires i).map (BulkWire.late P d k ω)) σ
  split <;> simp [Rat.zero_mul]

theorem after_keep_cost (k : BulkKeep v g) :
    (C.afterKeep k).cost P≤C.column.cost P := by
  unfold BulkColumn.cost
  apply rat_sum_map_le
  intro i _
  change (if k (C.mark i) then 0 else C.column.coeff i).abs*((C.column.wires i).length:Rat)*
      ((C.column.wires i).map (BulkWire.allow P)).prod ≤ _
  split
  · simp only [Rat.abs_zero,Rat.zero_mul]
    have p (L : List (BulkWire v g c)) : 0≤(L.map (BulkWire.allow P)).prod := by
      induction L with
      | nil => change (0:Rat)≤1; decide
      | cons a L ih => exact Rat.mul_nonneg (BulkWire.allow_nonneg P a) ih
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg) (p _)
  · exact Rat.le_refl

theorem transfer (d : Nat) (k : BulkKeep v g) (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (far : C.column.Far home (4*(P.rounds*(d+1))+2))
    (s lo e δ : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (a : GoodRead (allNativePorts v g) P.keepRate δ k (C.outer P))
    (b : GoodRead (planAddresses (bulkPlanSize P k) P.rounds) (planProb s) δ ω (C.middle P d k))
    (z : GoodRead (colorTapeAddresses P.stock (allNativePorts v g)) (colorTapeProb P.stock) δ σ
      (C.late P d k ω)) :
    Box (scoreOf (C.late P d k ω) σ-expectation P.keepRate (allNativePorts v g) (scoreOf (C.outer P)))
      (3*δ+C.column.cost P*e) := by
  unfold GoodRead at a b z
  rw [C.outer_point P k] at a
  rw [C.middle_score P d k] at b
  rw [C.late_score P d k ω,(C.afterKeep k).late_mean P d k ω home _ far] at z
  have m := (C.afterKeep k).middle_mean P d k home names far s lo e s0 s1 lo0 lo1 e0 gain
  have q := z.add (b.add (m.add a))
  rw [C.late_score P d k ω]
  have debit := Rat.mul_le_mul_of_nonneg_right (C.after_keep_cost P k) e0
  exact ⟨by have h := q.1; grind,by have h := q.2; grind⟩

end BHPT.AtomPrep.PinMerge.ProtectedBulkColumn
