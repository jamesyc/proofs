module
public import BHPT.AtomTraceLaw
public import BHPT.AtomReadProducts
public import BHPT.BinaryExposureControls
public import BHPT.AtomEdgeLaw

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble TerminalMoments
variable {v g : Nat}

/-- The literal numerator in the new-anchor reveal (A). The last
list contains only the already placed direct predecessors; bridge
predecessors affect eligibility but must not acquire a direct tag. -/
structure AnchorTags (v g : Nat) where
  base : Fin v→Rat
  slot : Fin g→Fin v→Rat
  direct : Fin v→Fin v→Rat

def AnchorTags.raw (T : AnchorTags v g) (i : Fin g) (older : List (Fin v)) (z : Fin v) : Rat :=
  T.base z*T.slot i z*(older.map (fun y => T.direct y z)).prod

structure AnchorTags.Bounded (T : AnchorTags v g) (C : Rat) : Prop where
  one : 1≤C
  base : ∀ z,0≤T.base z ∧ T.base z≤C
  slot : ∀ i z,0≤T.slot i z ∧ T.slot i z≤C
  direct : ∀ y z,0≤T.direct y z ∧ T.direct y z≤C

private theorem tag_prod_nonnegative (F : List β) (f : β→Rat)
    (h : ∀ x∈F,0≤f x) : 0≤(F.map f).prod := by
  induction F with
  | nil => change (0:Rat)≤1; decide
  | cons x F ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Rat.mul_nonneg (h x (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem tag_prod_upper (F : List β) (f : β→Rat) (C : Rat) (C0 : 0≤C)
    (h : ∀ x∈F,0≤f x ∧ f x≤C) : (F.map f).prod≤C^F.length := by
  induction F with
  | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,Rat.pow_zero]; exact Rat.le_refl
  | cons x F ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ]
    rw [Rat.mul_comm (C^F.length)]
    exact rat_mul_le_pair (h x (by simp)).2
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
      (tag_prod_nonnegative F f (fun a ha => (h a (List.mem_cons_of_mem _ ha)).1)) C0

theorem AnchorTags.raw_interval (T : AnchorTags v g) {C : Rat} (H : T.Bounded C)
    (i : Fin g) (older : List (Fin v)) (sz : older.length≤2) (z : Fin v) :
    0≤T.raw i older z ∧ T.raw i older z≤C^4 := by
  have C0 : 0≤C := by have h := H.one; grind
  have b := rat_mul_le_pair (H.base z).2 (H.slot i z).2 (H.slot i z).1 C0
  let f := fun y => T.direct y z
  have prod0 := tag_prod_nonnegative older f (fun y _ => (H.direct y z).1)
  have p := tag_prod_upper older f C C0 (fun y _ => H.direct y z)
  have step : C≤C*C := by
    have e := Rat.mul_le_mul_of_nonneg_left H.one C0
    rwa [Rat.mul_one] at e
  have g : C^older.length≤C^2 := by
    have e : older.length=0 ∨ older.length=1 ∨ older.length=2 := by omega
    rcases e with e|e|e <;> rw [e] <;> simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    · exact Rat.le_trans H.one step
    · exact step
    · exact Rat.le_refl
  have upper := rat_mul_le_pair b (Rat.le_trans p g) prod0 (Rat.mul_nonneg C0 C0)
  change 0≤T.base z*T.slot i z*(older.map f).prod ∧
    T.base z*T.slot i z*(older.map f).prod≤C^4
  refine ⟨Rat.mul_nonneg (Rat.mul_nonneg (H.base z).1 (H.slot i z).1) prod0, ?_⟩
  have eq : C*C*C^2=C^4 := by simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]; grind
  exact eq ▸ upper

def anchorSum (f : Fin v→Rat) : Rat := ((List.finRange v).map f).sum

def anchorNum (f : Fin v→Rat) (eligible : Fin v→Bool) (z : Fin v) : Rat :=
  if eligible z then f z else 0

def anchorReject (eligible : Fin v→Bool) : Nat :=
  ((List.finRange v).filter (fun z => !(eligible z))).length

theorem anchor_numerator_split (f : Fin v→Rat) (eligible : Fin v→Bool) :
    anchorSum f=anchorSum (anchorNum f eligible)+anchorSum (anchorNum f (fun z => !eligible z)) := by
  unfold anchorSum
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  cases h : eligible z <;> simp [anchorNum,h,Rat.add_zero,Rat.zero_add]

theorem anchor_reject_cost (f : Fin v→Rat) (eligible : Fin v→Bool) (L : Rat)
    (bound : ∀ z,0≤f z ∧ f z≤L) :
    0≤anchorSum (anchorNum f (fun z => !eligible z)) ∧
      anchorSum (anchorNum f (fun z => !eligible z))≤(anchorReject eligible:Rat)*L := by
  unfold anchorReject anchorSum anchorNum
  rw [←sum_filter_as_ite]
  exact ⟨sum_nonneg _ _ (fun z _ => (bound z).1), by
    have h := rat_sum_map_le ((List.finRange v).filter fun z => !eligible z) f
      (fun _ => L) (fun z _ => (bound z).2)
    rwa [rat_sum_const] at h⟩

/-- Normalizing the eligible row pays the raw weight of excluded
labels. The pointwise bound holds for the actual adaptive kernel. -/
theorem anchor_denom_bounds (f : Fin v→Rat) (eligible : Fin v→Bool)
    (L η : Rat) (bound : ∀ z,0≤f z ∧ f z≤L)
    (forecast : Box (anchorSum f-(v:Rat)) (η*(v:Rat))) :
    (v:Rat)-η*(v:Rat)-(anchorReject eligible:Rat)*L≤anchorSum (anchorNum f eligible) ∧
      anchorSum (anchorNum f eligible)≤(v:Rat)+η*(v:Rat) := by
  have e := anchor_numerator_split f eligible
  have s := anchor_reject_cost f eligible L bound
  obtain ⟨h,k⟩ := forecast
  exact ⟨by grind,by grind⟩

def anchorMeasure (f : Fin v→Rat) (eligible : Fin v→Bool) (z : Fin v) : Rat :=
  anchorNum f eligible z*(anchorSum (anchorNum f eligible))⁻¹

theorem anchor_measure_norm (f : Fin v→Rat) (allowed : Fin v→Bool)
    (p : 0<anchorSum (anchorNum f allowed)) :
    anchorSum (anchorMeasure f allowed)=1 := by
  unfold anchorSum anchorMeasure
  have e : (fun z => anchorNum f allowed z*(anchorSum (anchorNum f allowed))⁻¹)=
      fun z => (anchorSum (anchorNum f allowed))⁻¹*anchorNum f allowed z :=
    funext (fun _ => Rat.mul_comm _ _)
  rw [e,rat_sum_map_scale]
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt p)

theorem anchor_measure_bounds (f : Fin v→Rat) (allowed : Fin v→Bool) (v0 : 0<v)
    (L : Rat) (L0 : 0≤L) (good : ∀ z,0≤f z ∧ f z≤L)
    (half : (v:Rat)/2≤anchorSum (anchorNum f allowed)) (z : Fin v) :
    0≤anchorMeasure f allowed z ∧ anchorMeasure f allowed z≤2*L/(v:Rat) := by
  have vp : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have hp : 0<(v:Rat)/2 := Rat.mul_pos vp (Rat.inv_pos.mpr (by decide))
  have dp : 0<anchorSum (anchorNum f allowed) := by grind
  have u : 0≤anchorNum f allowed z ∧ anchorNum f allowed z≤L := by
    unfold anchorNum
    split
    · exact good z
    · exact ⟨Rat.le_refl,L0⟩
  have m : 0≤anchorMeasure f allowed z :=
    Rat.mul_nonneg u.1 (Rat.le_of_lt (Rat.inv_pos.mpr dp))
  refine ⟨m,?_⟩
  have r := Rat.mul_le_mul_of_nonneg_right half m
  have simpEq : anchorSum (anchorNum f allowed)*anchorMeasure f allowed z = anchorNum f allowed z := by
    unfold anchorMeasure
    rw [Rat.mul_comm (anchorNum f allowed z),←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt dp),Rat.one_mul]
  rw [simpEq] at r
  have rr := Rat.le_trans r u.2
  have inv := Rat.div_mul_cancel (a := 2*L) (Rat.ne_of_gt vp)
  apply Rat.le_of_mul_le_mul_right (c := (v:Rat)/2) _ hp
  rw [Rat.mul_comm ((v:Rat)/2) (anchorMeasure f allowed z)] at rr
  have ee : (2*L/(v:Rat))*((v:Rat)/2)=L := by
    have d := Rat.div_mul_cancel (a := L) (by decide : (2:Rat)≠0)
    grind
  rw [ee]
  exact rr

/-- Compiles the actual, history-dependent choice into the finite
trace sampler; the eligibility rule need not be deterministic
before the other anchor images are chosen. -/
def actualAnchorReveal (T : AnchorTags v g) (C : Rat) (H : T.Bounded C) (v0 : 0<v)
    (i : Fin g) (pred : Trace v→List (Fin v)) (allowed : Trace v→Fin v→Bool)
    (noThree : ∀ h,(pred h).length≤2)
    (half : ∀ h,(v:Rat)/2≤anchorSum (anchorNum (T.raw i (pred h)) (allowed h))) :
    RevealStep v (2*C^4/(v:Rat)) where
  mass h := anchorMeasure (T.raw i (pred h)) (allowed h)
  nonneg h z := (anchor_measure_bounds _ _ v0 _ (Rat.pow_nonneg (by have t := H.one; grind))
    (T.raw_interval H i (pred h) (noThree h)) (half h) z).1
  total h := anchor_measure_norm _ _ (by
    have e : 0<(v:Rat)/2 := Rat.mul_pos (Rat.natCast_pos.mpr v0) (Rat.inv_pos.mpr (by decide))
    have h' := half h
    grind)
  cap h z := (anchor_measure_bounds _ _ v0 _ (Rat.pow_nonneg (by have t := H.one; grind))
    (T.raw_interval H i (pred h) (noThree h)) (half h) z).2

end BHPT.AtomPrep
