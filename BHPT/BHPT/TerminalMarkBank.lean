module
public import BHPT.TerminalMarkCharges
public import BHPT.TerminalLiveMark

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

private def unitWeightedRead {α : Type} [DecidableEq α]
    (R : ReadTerm α) (unit : ∀ w,0≤R.eval w ∧ R.eval w≤1)
    (q cap : Rat) (b : Box q cap) : RangedRead α where
  addresses := R.addresses
  eval w := q*R.eval w
  reads w s agree := congrArg (q*·) (R.reads w s agree)
  width := cap
  width_nonneg := by have h := b.1; have k := b.2; grind
  range w s := by
    have lone := unit w
    have ltwo := unit s
    have hl := b.1
    have hr := b.2
    by_cases q0 : 0≤q
    · have h := Rat.mul_le_mul_of_nonneg_left lone.2 q0
      have k := Rat.mul_nonneg q0 ltwo.1
      rw [Rat.mul_one] at h
      grind
    · have m : 0≤-q := by grind
      have h := Rat.mul_le_mul_of_nonneg_left ltwo.2 m
      have k := Rat.mul_nonneg m lone.1
      rw [Rat.mul_one] at h
      grind

private theorem unit_weighted_bounded {α : Type} [DecidableEq α]
    (R : ReadTerm α) (unit : ∀ w,0≤R.eval w ∧ R.eval w≤1)
    (q cap : Rat) (b : Box q cap) (ω : α→Bool) :
    Box ((unitWeightedRead R unit q cap b).eval ω) cap := by
  change Box (q*R.eval ω) cap
  have u : Box (R.eval ω) 1 := ⟨Rat.le_trans (by decide) (unit ω).1,(unit ω).2⟩
  simpa only [Rat.mul_one] using b.mul u

/-- One normalized, signed guest-column of the actual native ordinary
slot experiment, marked by original guest-slot protection at another host.
The guest menu and weights are frozen before the shared draw. -/
structure MarkedSlotColumn (v g c : Nat) where
  origin : Fin v
  target : Fin v
  off : target≠origin
  ink : Fin c
  weight : Fin g→Rat
  cap : Rat
  bounded : ∀ i,Box (weight i) cap

namespace MarkedSlotColumn
variable (C : MarkedSlotColumn v g c) (P : BulkPaint v g c)

def mark (i : Fin g) : NativePort v g := guestSlotPort i C.target
def color (i : Fin g) : BulkWire v g c := .color (guestSlotPort i C.origin) C.ink

def outerBase (i : Fin g) : RangedRead (NativePort v g) :=
  unitWeightedRead _ (BulkWire.early_unit P (C.color i)) (C.weight i) C.cap (C.bounded i)

theorem outerBase_box (i : Fin g) (w : NativePort v g→Bool) :
    Box ((C.outerBase P i).eval w) (C.outerBase P i).width :=
  unit_weighted_bounded _ _ _ _ (C.bounded i) w

def outer : List (RangedRead (NativePort v g)) :=
  (List.finRange g).map fun i => (C.outerBase P i).liveMark (C.mark i)
    (C.outerBase_box P i)

noncomputable def middleBase (d : Nat) (k : BulkKeep v g) (i : Fin g) :
    RangedRead (PlanAddress (bulkPlanSize P k)) :=
  unitWeightedRead _ (BulkWire.middle_unit P d k (C.color i)) (C.weight i) C.cap (C.bounded i)

noncomputable def middle (d : Nat) (k : BulkKeep v g) :=
  (List.finRange g).map fun i => (C.middleBase P d k i).frozenMark (k (C.mark i))

noncomputable def lateBase (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (i : Fin g) : RangedRead (ColorAddress (NativePort v g) c) :=
  unitWeightedRead _ (BulkWire.late_unit P d k ω (C.color i)) (C.weight i) C.cap (C.bounded i)

noncomputable def late (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) :=
  (List.finRange g).map fun i => (C.lateBase P d k ω i).frozenMark (k (C.mark i))

theorem unchanged_budget {α : Type} [DecidableEq α] (U : List α) (R : Fin g→RangedRead α)
    (keep : NativePort v g→Bool) (Q : Nat) :
    VerifiedReadBudget U ((List.finRange g).map (fun i => (R i).frozenMark (keep (C.mark i)))) Q ↔
    VerifiedReadBudget U ((List.finRange g).map R) Q := by
  simp only [VerifiedReadBudget,frozen_mark_width,frozen_mark_total]

theorem outer_total :
    rangeTotal (allNativePorts v g) (C.outer P)=
      rangeTotal (allNativePorts v g) ((List.finRange g).map (C.outerBase P))+(g:Rat)*C.cap := by
  unfold outer
  rw [live_mark_total_exact (allNativePorts v g) (addresses_nodup ..) (List.finRange g)
    (C.outerBase P) C.mark (C.outerBase_box P)]
  apply congrArg (_+·)
  have absent i : C.mark i∉(C.outerBase P i).addresses :=
    other_slot_not_in_forecast P.bank i i C.origin C.target C.off
  simp only [absent,address_mem,true_and]
  change ((List.finRange g).map (fun _ => C.cap)).sum=(g:Rat)*C.cap
  rw [rat_sum_const,List.length_finRange]

theorem outer_width_at (i : Fin g) :
    addressWidth (C.outer P) (C.mark i)=
      addressWidth ((List.finRange g).map (C.outerBase P)) (C.mark i)+C.cap := by
  unfold outer
  rw [live_mark_width_exact (List.finRange g) (C.outerBase P) C.mark (C.outerBase_box P)]
  apply congrArg (_+·)
  have apart j : C.mark i∉(C.outerBase P j).addresses :=
    other_slot_not_in_forecast P.bank i j C.origin C.target C.off
  have inj j : C.mark i=C.mark j ↔ i=j := by
    constructor
    · intro h
      have q := congrArg literalPort h
      change literalPort (guestSlotPort i C.target)=literalPort (guestSlotPort j C.target) at q
      rw [guest_slot_literal,guest_slot_literal] at q
      exact congrArg Prod.fst (Sum.inr.inj q)
    · intro h
      rw [h]
  simp only [apart,inj,not_false_eq_true,and_true]
  let T := (List.finRange g).filter (fun j => decide (i=j))
  have perm : T.Perm [i] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange g).filter _) (by simp)).mpr
    intro j
    simp [Eq.comm]
  have eq := sum_filter_as_ite (List.finRange g) (fun j => decide (i=j)) (fun _ => C.cap)
  simp only [decide_eq_true_eq] at eq
  change ((List.finRange g).map (fun j => if i=j then C.cap else 0)).sum=C.cap
  rw [←eq,rat_sum_perm perm]
  simp [Rat.add_zero]

theorem outer_width_away (a : NativePort v g) (off : ∀ i,a≠C.mark i) :
    addressWidth (C.outer P) a=addressWidth ((List.finRange g).map (C.outerBase P)) a := by
  unfold outer
  rw [live_mark_width_exact (List.finRange g) (C.outerBase P) C.mark (C.outerBase_box P)]
  simp [off,rat_sum_const,Rat.mul_zero,Rat.add_zero]

end MarkedSlotColumn
end BHPT.AtomPrep.PinMerge
