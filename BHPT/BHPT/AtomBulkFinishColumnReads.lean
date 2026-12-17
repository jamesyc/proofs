module
public import BHPT.AtomBulkFinishColumn
public import BHPT.AtomTwoReadFamilies
public import BHPT.AtomSampleAmplifier

@[expose] public section

/-! # Concrete read credits for mixed columns

A key can be either name of a source. Reverse-read width uses the
injectivity of the key map and two actual name balls, while total
credit counts the union in each term on the finite tape.
-/

namespace BHPT.AtomPrep.PinMerge.BulkColumn
open Coins Nibble PinColor Binary
variable {v g c : Nat} {α : Type} [DecidableEq α]

def Calibrated (C : BulkColumn v g c) (M : Nat) : Prop :=
  0<C.arity ∧ (v:Rat)*C.cap≤(M:Rat) ∧ (C.count:Rat)*C.cap≤(M:Rat)

variable (C : BulkColumn v g c) (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ z a,0≤(signal z).eval a ∧ (signal z).eval a≤1)

theorem column_width
    (H : Name v g→Name v g→Prop) (E : Name v g→List (Name v g))
    (cover : ∀ {x y},H x y→y∈E x) (D : Nat) (degree : ∀ x,(E x).length≤D)
    (r : Nat) (x : α) (source : Name v g × Name v g)
    (loc : ∀ z,x∈(signal z).addresses→PairWithin H r source z.pair) :
    addressWidth (C.row signal unit) x≤((C.arity*(2*(D+1)^r):Nat):Rat)*C.cap := by
  letI : BEq α := instBEqOfDecidableEq
  let L := List.finRange C.count
  let F := fun i => decide (x∈(C.event signal unit i).addresses)
  have h : (L.filter F).length≤C.arity*(sourceNameBalls E r source).length := by
    apply C.hit_bound (L.filter F) ((List.nodup_finRange _).filter _)
    · intro i hi
      have a : x∈productReads ((C.wires i).map signal) :=
        of_decide_eq_true (List.mem_filter.mp hi).2
      obtain ⟨t,m,h⟩ := List.mem_flatMap.mp a
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      refine ⟨z,hz,?_⟩
      unfold sourceNameBalls
      rcases loc z h with b|b
      · exact ⟨List.mem_append_left _ (within_walk_ball E cover _ _ _ b.1),
          List.mem_append_right _ (within_walk_ball E cover _ _ _ b.2)⟩
      · exact ⟨List.mem_append_right _ (within_walk_ball E cover _ _ _ b.2),
          List.mem_append_left _ (within_walk_ball E cover _ _ _ b.1)⟩
  have p : (sourceNameBalls E r source).length≤2*(D+1)^r := by
    have l := walk_ball_length E D degree r source.1
    have a := walk_ball_length E D degree r source.2
    unfold sourceNameBalls
    rw [List.length_append]
    omega
  have q : (L.filter F).length≤C.arity*(2*(D+1)^r) := by
    exact Nat.le_trans h (Nat.mul_le_mul_left C.arity p)
  have e : addressWidth (C.row signal unit) x=((L.filter F).map fun _ => C.cap).sum := by
    unfold addressWidth row
    rw [List.map_map,sum_filter_as_ite]
    simp only [F,Function.comp_def,decide_eq_true_eq,L]
    rfl
  rw [e,rat_sum_const]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr q) C.cap0

theorem column_total (U : List α) (nd : U.Nodup) (R : Nat)
    (price : ∀ z,(U.filter fun x => decide (x∈(signal z).addresses)).length≤R) :
    rangeTotal U (C.row signal unit)≤(C.count:Rat)*(((C.arity*R:Nat):Rat)*C.cap) := by
  letI : BEq α := instBEqOfDecidableEq
  let read := fun z => U.filter fun x => decide (x∈(signal z).addresses)
  have w (i : Fin C.count) (_ : i∈List.finRange C.count) :
      (((U.filter fun x => decide (x∈(C.event signal unit i).addresses)).length:Nat):Rat)*
        (C.event signal unit i).width≤((C.arity*R:Nat):Rat)*C.cap := by
    apply Rat.mul_le_mul_of_nonneg_right _ C.cap0
    apply Rat.natCast_le_natCast.mpr
    apply Nat.le_trans _ (Nat.mul_le_mul_right R (C.width i))
    apply Nat.le_trans _ (flatMap_length_bound (C.wires i) read R (fun z _ => price z))
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro x hx
    obtain ⟨m,h⟩ := List.mem_filter.mp hx
    have q : x∈productReads ((C.wires i).map signal) := of_decide_eq_true h
    obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp q
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact List.mem_flatMap.mpr ⟨z,hz,List.mem_filter.mpr ⟨m,decide_eq_true hx⟩⟩
  have b := rat_sum_map_le (List.finRange C.count) _ _ w
  rw [rat_sum_const,List.length_finRange] at b
  unfold rangeTotal row
  rw [List.map_map]
  exact b

theorem from_bounds (U : List α) (M A a b : Nat) (v0 : 0<v) (M0 : 0<M)
    (cal : C.Calibrated M) (A0 : 0<A) (small : A*M≤sampleScale v) (l : a≤A) (r : b≤A)
    (w : ∀ x,addressWidth (C.row signal unit) x≤(a:Rat)*C.cap)
    (h : rangeTotal U (C.row signal unit)≤(C.count:Rat)*((b:Rat)*C.cap)) :
    VerifiedReadBudget U (C.row signal unit) (sampleScale v) := by
  apply read_budget_of_envelope U _ _ _ _ (Rat.mul_nonneg Rat.natCast_nonneg C.cap0) w h
  apply sample_amplification_fits v (A*M) v0 (Nat.mul_pos A0 M0) small
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg C.cap0)
  · apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.natCast_mul]
    have u := Rat.mul_le_mul_of_nonneg_left cal.2.1 (show 0≤(a:Rat) from Rat.natCast_nonneg)
    have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr l)
      (show 0≤(M:Rat) from Rat.natCast_nonneg)
    grind
  · rw [Rat.natCast_mul]
    have u := Rat.mul_le_mul_of_nonneg_left cal.2.2 (show 0≤(b:Rat) from Rat.natCast_nonneg)
    have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr r)
      (show 0≤(M:Rat) from Rat.natCast_nonneg)
    grind

private theorem support_self (U : List α) (nd : U.Nodup) (W : List α) :
    (U.filter fun x => decide (x∈W)).length≤W.length :=
  List.Nodup.length_le_of_subset (nd.filter _) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem verified (P : BulkPaint v g c) (d : Nat) (home : Fin g→Fin v→Prop)
    (names : P.bank.named home) (E : Name v g→List (Name v g))
    (cover : ∀ {x y},hubIncidence home x y→y∈E x)
    (D : Nat) (degree : ∀ x,(E x).length≤D)
    (M : Nat) (v0 : 0<v) (M0 : 0<M) (cal : C.Calibrated M)
    (small : bulkReadAmplifier C.arity c D P.rounds d*M≤sampleScale v) :
    VerifiedReadBudget (allNativePorts v g) (C.early P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (C.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (C.late P d k ω) (sampleScale v)) := by
  obtain ⟨cW,cT,oW,oT,mW,mT⟩ := bulk_read_amplifier_bounds C.arity c D P.rounds d
  have nodup : (allNativePorts v g).Nodup := addresses_nodup .. 
  constructor
  · apply C.from_bounds _ _ _ _ _ _ _ v0 M0 cal (bulk_read_amplifier_pos ..) small oW oT
    · intro x
      apply C.column_width _ _ _ E cover D degree 2 x (atomPair (literalPort x))
      intro z h
      rw [BulkWire.early_support] at h
      exact pair_reverse (hub_incidence_symm home)
        (native_forecast_proxy P.bank home names _ _ h)
    · apply C.column_total _ _ _ nodup
      intro z
      rw [BulkWire.early_support]
      have w := native_input_ports_count P.bank home names E cover D degree _ nodup z.atPort.1
      apply Nat.le_trans _ w
      apply List.Nodup.length_le_of_subset (nodup.filter _)
      intro x hx
      obtain ⟨m,u⟩ := List.mem_filter.mp hx
      simp only [decide_eq_true_eq] at u
      exact List.mem_filter.mpr ⟨m,decide_eq_true u⟩
  constructor
  · intro k
    apply C.from_bounds _ _ _ _ _ _ _ v0 M0 cal (bulk_read_amplifier_pos ..) small mW mT
    · intro x
      apply C.column_width _ _ _ E cover D degree _ x
        (P.bank.fiberName home names P.rounds k (labelKey x)).pair
      intro z h
      rw [BulkWire.middle_support] at h
      exact P.bank.merge_tag_read_near home names P.rounds d k P.stock x z.atPort h
    · have nd := plan_addresses_nodup (bulkPlanSize P k) P.rounds
      apply C.column_total _ _ _ nd
      intro z
      rw [BulkWire.middle_support]
      exact Nat.le_trans (support_self _ nd _)
        (P.bank.merge_tag_read_card P.rounds d k P.stock z.atPort)
  · intro k ω
    apply C.from_bounds _ _ _ _ _ _ _ v0 M0 cal (bulk_read_amplifier_pos ..) small cW cT
    · intro x
      have q := C.column_width (BulkWire.late P d k ω) (BulkWire.late_unit P d k ω)
        (fun _ _ => False) (fun _ => []) (fun h => False.elim h)
        0 (fun _ => Nat.zero_le _) 0 x (atomPair (literalPort x.1)) (by
          intro z h
          rw [BulkWire.late_support] at h
          rw [color_addresses_one_port P.stock z.atPort.1 h]
          exact pair_self _ _ _)
      simpa only [Nat.pow_zero,Nat.mul_one] using q
    · have nd := color_tape_addresses_nodup P.stock _ nodup
      apply C.column_total _ _ _ nd
      intro z
      rw [BulkWire.late_support]
      apply Nat.le_trans (support_self _ nd _)
      unfold colorPortAddresses
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (by simp [ColorStock.alphabet])

end BHPT.AtomPrep.PinMerge.BulkColumn
