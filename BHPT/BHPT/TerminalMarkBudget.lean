module
public import BHPT.TerminalMarkWeight
public import BHPT.AtomStockPaintS
public import BHPT.BinaryParameters

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.MarkedSlotColumn
open Coins Nibble PinColor Binary
variable {v g c : Nat} (C : MarkedSlotColumn v g c) (P : BulkPaint v g c)

/-- An unmarked single-wire column with the same charges as the
ordinary native bases. No concentration theorem is duplicated here. -/
def baseColumn (cap0 : 0≤C.cap) : BulkColumn v g c where
  count := g
  arity := 1
  key := Sum.inr
  coverage L nd Y all := by
    have h : (L.map (Sum.inr : Fin g→Name v g)).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne e => ne (Sum.inr.inj e)))
    have s := List.Nodup.length_le_of_subset h (l₂:=Y) (by
      intro j m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      exact all i hi)
    simpa only [List.length_map,Nat.one_mul] using s
  wires i := [C.color i]
  width _ := by simp
  reads i w mem := by
    have h := List.mem_singleton.mp mem
    subst w
    unfold BulkWire.pair BulkWire.atPort MarkedSlotColumn.color
    rw [guest_slot_literal]
    exact .inl rfl
  coeff := C.weight
  cap := C.cap
  cap0 := cap0
  small := C.bounded

private theorem width_charges {α : Type} [DecidableEq α] (cap0 : 0≤C.cap)
    (R : Fin g→RangedRead α) (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ w t,0≤(signal w).eval t ∧ (signal w).eval t≤1)
    (addresses : ∀ i,(R i).addresses=(signal (C.color i)).addresses)
    (width : ∀ i,(R i).width=C.cap) (a : α) :
    addressWidth ((List.finRange g).map R) a=
      addressWidth ((C.baseColumn cap0).row signal unit) a := by
  unfold addressWidth BulkColumn.row
  rw [List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [addresses,width,baseColumn,BulkColumn.event,productReads]

private theorem total_charges {α : Type} [DecidableEq α] (cap0 : 0≤C.cap)
    (R : Fin g→RangedRead α) (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ w t,0≤(signal w).eval t ∧ (signal w).eval t≤1)
    (addresses : ∀ i,(R i).addresses=(signal (C.color i)).addresses)
    (width : ∀ i,(R i).width=C.cap) (U : List α) :
    rangeTotal U ((List.finRange g).map R)=
      rangeTotal U ((C.baseColumn cap0).row signal unit) := by
  rw [←exact_width_double_count,←exact_width_double_count]
  apply congrArg List.sum
  exact List.map_congr_left (fun a _ => C.width_charges cap0 R signal unit addresses width a)

private theorem budget_charges {α : Type} [DecidableEq α] (cap0 : 0≤C.cap)
    (R : Fin g→RangedRead α) (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ w t,0≤(signal w).eval t ∧ (signal w).eval t≤1)
    (addresses : ∀ i,(R i).addresses=(signal (C.color i)).addresses)
    (width : ∀ i,(R i).width=C.cap) (U : List α) (Q : Nat) :
    VerifiedReadBudget U ((List.finRange g).map R) Q ↔
      VerifiedReadBudget U ((C.baseColumn cap0).row signal unit) Q := by
  unfold VerifiedReadBudget
  simp only [C.width_charges cap0 R signal unit addresses width,
    C.total_charges cap0 R signal unit addresses width]

theorem verified (d : Nat) (home : Fin g→Fin v→Prop)
    (names : P.bank.named home) (E : Name v g→List (Name v g))
    (cover : ∀ {x y},hubIncidence home x y→y∈E x)
    (D M : Nat) (degree : ∀ x,(E x).length≤D)
    (v0 : 0<v) (M0 : 0<M) (cap0 : 0≤C.cap)
    (vNorm : (v:Rat)*C.cap≤(M:Rat)) (gNorm : (g:Rat)*C.cap≤(M:Rat))
    (small : (bulkReadAmplifier 1 c D P.rounds d+1)*M≤sampleScale v) :
    VerifiedReadBudget (allNativePorts v g) (C.outer P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (C.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (C.late P d k ω) (sampleScale v)) := by
  classical
  let base := C.baseColumn cap0
  let U := allNativePorts v g
  let B := bulkReadAmplifier 1 c D P.rounds d
  let S := (B+1)*M
  have nd : U.Nodup := addresses_nodup .. 
  have cal : base.Calibrated M := ⟨by change 0<1; decide,vNorm,gNorm⟩
  have unmarked := base.verified P d home names E cover D degree M v0 M0 cal
    (show B*M≤sampleScale v from Nat.le_trans (Nat.mul_le_mul_right M (by omega)) small)
  refine ⟨?_, ?_, ?_⟩
  · let L := (List.finRange g).map (C.outerBase P)
    let a := 2*(D+1)^2
    let b := 2*((D+1)^2)^2
    have ow (x) : addressWidth L x≤(a:Rat)*C.cap := by
      unfold L
      rw [C.width_charges cap0 _ (BulkWire.early P) (BulkWire.early_unit P)
        (fun _ => rfl) (fun _ => rfl)]
      have h := base.column_width (BulkWire.early P) (BulkWire.early_unit P)
        (hubIncidence home) E cover D degree 2 x (atomPair (literalPort x))
      have out : ∀ z : BulkWire v g c,x∈(BulkWire.early P z).addresses→
          PairWithin (hubIncidence home) 2 (atomPair (literalPort x)) z.pair := by
        intro z h
        rw [BulkWire.early_support] at h
        exact pair_reverse (hub_incidence_symm home)
          (native_forecast_proxy P.bank home names _ _ h)
      have q := h out
      change _≤((1*a:Nat):Rat)*C.cap at q
      simpa only [Nat.one_mul] using q
    have ot : rangeTotal U L≤(g:Rat)*((b:Rat)*C.cap) := by
      unfold L
      rw [C.total_charges cap0 _ (BulkWire.early P) (BulkWire.early_unit P)
        (fun _ => rfl) (fun _ => rfl)]
      have q := base.column_total (BulkWire.early P) (BulkWire.early_unit P) U nd b (by
        intro z
        rw [BulkWire.early_support]
        have w := native_input_ports_count P.bank home names E cover D degree _ nd z.atPort.1
        apply Nat.le_trans _ w
        apply List.Nodup.length_le_of_subset (nd.filter _)
        intro x hx
        obtain ⟨m,u⟩ := List.mem_filter.mp hx
        simp only [decide_eq_true_eq] at u
        exact List.mem_filter.mpr ⟨m,decide_eq_true u⟩)
      change _≤(g:Rat)*(((1*b:Nat):Rat)*C.cap) at q
      simpa only [Nat.one_mul] using q
    have w (x) : addressWidth (C.outer P) x≤((a+1:Nat):Rat)*C.cap := by
      have o := ow x
      rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
      by_cases m : ∃ i,x=C.mark i
      · obtain ⟨i,rfl⟩ := m
        rw [C.outer_width_at P]
        exact Rat.add_le_add_right.mpr o
      · rw [C.outer_width_away P x (fun i h => m ⟨i,h⟩)]
        have e : (a:Rat)*C.cap≤(a:Rat)*C.cap+C.cap := by grind
        exact Rat.le_trans o e
    have t : rangeTotal U (C.outer P)≤(g:Rat)*(((b+1:Nat):Rat)*C.cap) := by
      rw [C.outer_total P,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul,Rat.mul_add]
      exact Rat.add_le_add_right.mpr ot
    have ⟨_,_,oa,ob,_,_⟩ := bulk_read_amplifier_bounds 1 c D P.rounds d
    have ale : a+1≤B+1 := by simpa only [Nat.one_mul] using Nat.add_le_add_right oa 1
    have ble : b+1≤B+1 := by simpa only [Nat.one_mul] using Nat.add_le_add_right ob 1
    have vR := Rat.natCast_pos.mpr v0
    apply read_budget_of_envelope U _ _ _ _
      (Rat.mul_nonneg Rat.natCast_nonneg cap0) w t
    apply sample_amplification_fits v S v0 (Nat.mul_pos (Nat.zero_lt_succ _) M0) small
    · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg cap0)
    · apply Rat.le_of_mul_le_mul_right _ vR
      rw [Rat.div_mul_cancel (Rat.ne_of_gt vR),Rat.natCast_mul]
      have u := Rat.mul_le_mul_of_nonneg_left vNorm (show 0≤((a+1:Nat):Rat) from Rat.natCast_nonneg)
      have m := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ale)
        (show 0≤(M:Rat) from Rat.natCast_nonneg)
      grind
    · rw [Rat.natCast_mul]
      have u := Rat.mul_le_mul_of_nonneg_left gNorm (show 0≤((b+1:Nat):Rat) from Rat.natCast_nonneg)
      have m := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ble)
        (show 0≤(M:Rat) from Rat.natCast_nonneg)
      grind
  · intro k
    unfold middle
    rw [C.unchanged_budget,C.budget_charges cap0 _ (BulkWire.middle P d k)
      (BulkWire.middle_unit P d k) (fun _ => rfl) (fun _ => rfl)]
    exact unmarked.2.1 k
  · intro k ω
    unfold late
    rw [C.unchanged_budget,C.budget_charges cap0 _ (BulkWire.late P d k ω)
      (BulkWire.late_unit P d k ω) (fun _ => rfl) (fun _ => rfl)]
    exact unmarked.2.2 k ω

end BHPT.AtomPrep.PinMerge.MarkedSlotColumn

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor TerminalMoments Binary
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    (J : TipBook R A n) (T : SColorTargets B C)

theorem ordinary_color_floor (m : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ)
    (protect : C.ρ<1) (y : Fin v) (i : Fin g) :
    C.κ/20≤((T.bulkPaint m scale protect).stock (guestSlotPort i y)).wanted SColorScale.ink.ordinarySlot := by
  change C.κ/20≤T.want (guestSlotPort i y) 0
  rw [T.slot_colors]
  change C.κ/20≤T.ordinary i y+C.κ/20
  have h := T.ordinary_nonneg i y
  grind

def markedSlotNormalizer (C : SColorScale) : Nat :=
  natCeil (4*(C.κ/20)⁻¹)

theorem markedSlotNormalizer_pos (C : SColorScale) : 0<markedSlotNormalizer C := by
  apply natCeil_positive
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr
    (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))

/-- The ordinary marked column uses the actual S palette floor.
A single extra outer read changes the read amplifier from A to A+1;
the existing cutoff absorbs this using twice the stated normalizer. -/
theorem s_marked_slot_budget
    (m d Deg : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (y z : Fin v) (away : z≠y) (f : D.LeafID→Rat)
    (bound : ∀ u,Box (f u) 1) (guests : g≤2*v)
    (home : Fin g→Fin v→Prop) (named : B.named home)
    (E : Name v g→List (Name v g)) (cover : ∀ {x y},hubIncidence home x y→y∈E x)
    (degree : ∀ x,(E x).length≤Deg)
    (small : bulkReadAmplifier 1 5 Deg m d*(2*markedSlotNormalizer C)≤sampleScale v) :
    let P := T.bulkPaint m scale protect
    let k0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
    let col := J.ordinaryMarkedColumn P y z away SColorScale.ink.ordinarySlot
      f (C.κ/20) k0 (ordinary_color_floor T m scale protect y) bound
    VerifiedReadBudget (allNativePorts v g) (col.outer P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (col.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (col.late P d k ω) (sampleScale v)) := by
  intro P k0 col
  let a := C.κ/20
  let M := markedSlotNormalizer C
  have a0 : 0<a := k0
  have ai := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have vR := Rat.natCast_pos.mpr J.v0
  have vInv := Rat.le_of_lt (Rat.inv_pos.mpr vR)
  have cap0 : 0≤col.cap := Rat.mul_nonneg (Rat.mul_nonneg (by decide) ai) vInv
  have upper : 4*a⁻¹≤(M:Rat) :=
    (natCeil_between _ (Rat.mul_nonneg (by decide) ai)).1
  have eq : (v:Rat)*col.cap=2*a⁻¹ := by
    change (v:Rat)*(2*a⁻¹*(v:Rat)⁻¹)=_
    have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vR)
    grind
  have vNorm : (v:Rat)*col.cap≤(M:Rat) := by rw [eq];grind
  have gNorm : (g:Rat)*col.cap≤(M:Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr guests) cap0
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,eq] at h
    grind
  have pay : (bulkReadAmplifier 1 5 Deg P.rounds d+1)*M≤sampleScale v := by
    have amp := bulk_read_amplifier_pos 1 5 Deg m d
    have h : bulkReadAmplifier 1 5 Deg m d+1≤bulkReadAmplifier 1 5 Deg m d*2 := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right M h) (by rwa [Nat.mul_assoc])
  exact col.verified P d home named E cover Deg M degree J.v0 (markedSlotNormalizer_pos C)
    cap0 vNorm gNorm pay

end BHPT.AtomPrep.AtomDecomposition.TipBook
