module
public import BHPT.TerminalOrdinaryIdeal
public import BHPT.AtomBulkFinishColumnReads

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary

/-- One single-color wire per guest, with its original degree weight.
Weights must be fixed for the draw used for their concentration. -/
def weightedGuestSlot {v g c : Nat} (y : Fin v) (ink : Fin c)
    (weight : Fin g→Rat) (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ i,Box (weight i) cap) : BulkColumn v g c where
  count := g
  arity := 1
  key := Sum.inr
  coverage L nd Y h := by
    have no : (L.map (Sum.inr : Fin g→Name v g)).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne e => ne (Sum.inr.inj e)))
    have sz := List.Nodup.length_le_of_subset no (l₂:=Y) (by
      intro a m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      exact h i hi)
    simpa only [List.length_map,Nat.one_mul] using sz
  wires i := [.color (guestSlotPort i y) ink]
  width _ := Nat.le_refl _
  reads i w h := by
    rw [List.mem_singleton] at h
    subst w
    change _ = (atomPair (literalPort (guestSlotPort i y))).1 ∨
      _ = (atomPair (literalPort (guestSlotPort i y))).2
    rw [guest_slot_literal]
    exact .inl rfl
  coeff := weight
  cap := cap
  cap0 := cap0
  small := bound

namespace BulkColumn
variable {v g c : Nat} (y : Fin v) (ink : Fin c)
    (w : Fin g→Rat) (p : Rat) (p0 : 0≤p) (small : ∀ i,Box (w i) p)
    (P : BulkPaint v g c)

theorem weighted_slot_far (home : Fin g→Fin v→Prop) (r : Nat) :
    (weightedGuestSlot y ink w p p0 small).Far home r := by
  intro i
  exact List.pairwise_cons.mpr ⟨by simp,List.Pairwise.nil⟩

theorem weighted_slot_expected :
    (weightedGuestSlot y ink w p p0 small).Estimate P =
      ((List.finRange g).map fun i => w i*P.density (guestSlotPort i y,ink)).sum := by
  unfold Estimate
  simp only [weightedGuestSlot,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
  rfl

theorem weighted_slot_observed (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c) :
    scoreOf ((weightedGuestSlot y ink w p p0 small).late P d k ω) σ =
      ((List.finRange g).map fun i => w i*BulkSlice.BulkPaintRead
        (fun a => P.bank.portState P.rounds d k a ω) σ P (guestSlotPort i y,ink)).sum := by
  unfold late
  rw [score]
  simp only [weightedGuestSlot,productValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
  rfl

theorem weighted_slot_cost (m : Rat) (hosts : (g:Rat)*p≤m) :
    (weightedGuestSlot y ink w p p0 small).cost P≤m := by
  have h := rat_sum_map_le (List.finRange g) (fun i => (w i).abs) (fun _ => p) (fun i _ => box_abs_le (small i))
  rw [rat_sum_const,List.length_finRange] at h
  unfold cost
  simp only [weightedGuestSlot,List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,
    BulkWire.allow,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
  exact Rat.le_trans h hosts

end BulkColumn
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor Binary AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

def degreeKeep (y : Fin v) (i : Fin g) : Prop :=
  (B.sparse.ground B.bank.roster B.reach).common i [y]

open scoped Classical in
noncomputable def degreeSlotCoeff (y : Fin v) (i : Fin g) :=
  if B.degreeKeep y i then B.ideal i y B.degreeField /
    ((v:Rat)*(v:Rat)*B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)) else 0

open scoped Classical in
noncomputable def degreeErase (y : Fin v) :=
  ((List.finRange g).map fun i => if B.degreeKeep y i then 0 else B.ideal i y B.degreeField).sum

noncomputable def degreeSlotColumn (y : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.degreeSlotCoeff y i) p) :=
  weightedGuestSlot y B.ink.ordinarySlot (B.degreeSlotCoeff y) p p0 cap

theorem degree_slot_mean (y : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.degreeSlotCoeff y i) p)
    (stock : ∀ i,0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)) :
    ((v:Rat)*(v:Rat))*(B.degreeSlotColumn y p p0 cap).Estimate B.paint =
      B.uncoloredDegree y-B.degreeErase y := by
  classical
  rw [degreeSlotColumn,BulkColumn.weighted_slot_expected,←rat_sum_map_scale]
  unfold uncoloredDegree degreeErase
  rw [←rat_sum_map_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : B.degreeKeep y i
  · have k := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))
    have v2 := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))
      (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)))
    have d := Rat.ne_of_gt (stock i)
    have prod := Rat.div_mul_cancel (a:=B.ideal i y B.degreeField)
      (Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos
        (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))
        (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))) (stock i)))
    rw [degreeSlotCoeff,ite_eq_left h,ite_eq_left h]
    grind
  rw [degreeSlotCoeff,ite_eq_right h,ite_eq_right h,Rat.zero_mul,Rat.mul_zero,Rat.sub_self]

theorem degree_slot_on_tape (y : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.degreeSlotCoeff y i) p)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (status : B.status=(fun a => B.paint.bank.portState B.paint.rounds d k a ω))
    (_stock : ∀ i,0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)) :
    ((v:Rat)*(v:Rat))*scoreOf ((B.degreeSlotColumn y p p0 cap).late B.paint d k ω) B.tape =
      B.incidentPlan y := by
  classical
  rw [degreeSlotColumn,BulkColumn.weighted_slot_observed,←status,←rat_sum_map_scale]
  unfold incidentPlan
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change _ = (if B.degreeKeep y i then slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y else 0)*B.ideal i y B.degreeField
  by_cases h : B.degreeKeep y i
  · rw [degreeSlotCoeff,ite_eq_left h,ite_eq_left h,slotFactor,rawFactor]
    have inv := Rat.inv_mul_rev ((v:Rat)*(v:Rat)) (B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    have ok := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
    have e := Rat.mul_inv_cancel ((v:Rat)*(v:Rat)) (Rat.ne_of_gt (Rat.mul_pos ok ok))
    simp only [Rat.div_def,inv]
    grind
  rw [degreeSlotCoeff,ite_eq_right h,ite_eq_right h,Rat.zero_mul,Rat.mul_zero,Rat.zero_mul]

/-- The whole ordinary degree column is the observed color-column sum.
Its error is the existing sampler's error, times v² in the board's
unscaled convention. The erasure debit contains only the actual mask. -/
theorem degree_slot_comparison (y : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ i,Box (B.degreeSlotCoeff y i) p)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (status : B.status=(fun a => B.paint.bank.portState B.paint.rounds d k a ω))
    (stock : ∀ i,0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (δ e : Rat)
    (read : let X := B.degreeSlotColumn y p p0 cap
      Box (scoreOf (X.late B.paint d k ω) B.tape-X.Estimate B.paint) (3*δ+X.cost B.paint*e)) :
    B.uncoloredDegree y - B.degreeErase y -
        ((v:Rat)*(v:Rat))*(3*δ+(B.degreeSlotColumn y p p0 cap).cost B.paint*e) ≤ B.incidentPlan y := by
  have h := Rat.mul_le_mul_of_nonneg_left read.1
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) (Rat.natCast_nonneg (a:=v)))
  rw [show ∀ a b c : Rat,a*(b-c)=a*b-a*c by intros;grind] at h
  rw [B.degree_slot_mean y p p0 cap stock,B.degree_slot_on_tape y p p0 cap d k ω status stock] at h
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor Binary AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} (B : BulkBoard R v c)

theorem degree_ideal_cap (cost : D.Costed w v L) (y : Fin v) (i : Fin g)
    (within : (F i).order≤v) :
    0≤B.ideal i y B.degreeField ∧ B.ideal i y B.degreeField≤3*(v:Rat)*B.amp := by
  have nonneg (a : Fin D.jobs.length) (x : B.Idx a) : 0≤B.degreeField a x :=
    Rat.natCast_nonneg
  have role (a : Fin D.jobs.length) (x : B.Idx a) :
      ((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials x.val)).first y ≤ B.amp := by
    have r := (B.cell a).trials.point ((B.cell a).root.polarity (B.cell a).trials x.val) y
    have v0 := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
    have e := Rat.mul_le_mul_of_nonneg_left r (Rat.le_of_lt v0)
    unfold EdgeLaw.onHost at e
    have k := Rat.mul_inv_cancel ((v:Rat)) (Rat.ne_of_gt v0)
    simp only [Rat.div_def] at e
    apply Rat.le_trans _ B.rate
    grind
  have pos := Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant
  constructor
  · apply sum_nonneg
    intro a _
    apply sum_nonneg
    intro x _
    exact Rat.mul_nonneg (nonneg a x) (Rat.le_of_lt ((EdgeLaw.orient _ _).first_pos y))
  have h := rat_sum_map_le (D.atGuest i) _ _ (fun a _ =>
    rat_sum_map_le (List.finRange (B.job a).free) _ _ (fun x _ =>
      Rat.mul_le_mul_of_nonneg_left (role a x) (nonneg a x)))
  change B.ideal i y B.degreeField≤B.total i (fun a x => B.degreeField a x*B.amp) at h
  have eq : B.total i (fun a x => B.degreeField a x*B.amp)=
      B.amp*(B.volume i (fun a x => localDegree (B.job a) x):Rat) := by
    rw [←B.price i]
    unfold degreeField
    simp only [Rat.mul_comm]
  rw [eq] at h
  apply Rat.le_trans h
  have cap := B.volume_cap cost within (fun a x => localDegree (B.job a) x)
    (fun a x => by unfold AtomTemplate.siteWeight localDegree;omega)
  have cap' := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr cap) pos
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at cap'
  grind

theorem degree_coeff_bound (cost : D.Costed w v L) (y : Fin v) (i : Fin g)
    (within : (F i).order≤v) (s : Rat) (s0 : 0<s)
    (stock : s≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)) :
    Box (B.degreeSlotCoeff y i) ((3*B.amp/s)/(v:Rat)) := by
  classical
  have h := B.degree_ideal_cap cost y i within
  have s' : 0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot) := by grind
  have v' := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have amp0 := Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant
  have rhs0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) amp0)
    (Rat.le_of_lt (Rat.inv_pos.mpr s0))) (Rat.le_of_lt (Rat.inv_pos.mpr v'))
  rw [degreeSlotCoeff]
  split
  · constructor
    · have d := Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos v' v') s')
      have n := Rat.mul_nonneg h.1 (Rat.le_of_lt d)
      change -(3*B.amp/s/(v:Rat))≤B.ideal i y B.degreeField*((v:Rat)*(v:Rat)*_)⁻¹
      grind
    · have div0 := Rat.mul_pos (Rat.mul_pos v' v') s'
      apply Rat.le_of_mul_le_mul_right _ div0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt div0)]
      have c := Rat.mul_le_mul_of_nonneg_left stock
        (Rat.mul_nonneg rhs0 (Rat.mul_nonneg (Rat.le_of_lt v') (Rat.le_of_lt v')))
      have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt s0)
      have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt v')
      simp only [Rat.div_def] at c ⊢
      have lc (a b c : Rat) : a*(b*c)=b*(a*c) := by rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
      have eq1 : (3*B.amp*s⁻¹*(v:Rat)⁻¹)*((v:Rat)*(v:Rat))*s =
          3*(v:Rat)*B.amp := by
        calc
          _ = (3*(v:Rat)*B.amp)*((s*s⁻¹)*((v:Rat)*(v:Rat)⁻¹)) := by
            simp only [Rat.mul_comm,Rat.mul_assoc,lc]
          _ = _ := by rw [a,b,Rat.mul_one,Rat.mul_one]
      rw [eq1] at c
      apply Rat.le_trans h.2
      rw [←Rat.mul_assoc]
      exact c
  exact ⟨by grind,rhs0⟩
end BHPT.AtomPrep.PinMerge.BulkBoard
