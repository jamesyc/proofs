module
public import BHPT.AtomInnerColorProduct

@[expose] public section

namespace BHPT.Coins

open Nibble
variable {α : Type} [DecidableEq α]

def stickMass (L : List α) (w : α→Rat) : Rat := (L.map w).sum

/-- Bernoulli probability at the current suffix of a finite
categorical law. If the suffix has mass zero the unused decision
has probability zero. -/
def stickProb (w : α→Rat) : List α→α→Rat
  | [],_ => 0
  | a::L,x => if x=a then
      if 0<stickMass (a::L) w then w a/stickMass (a::L) w else 0
    else stickProb w L x

def stickChoice (ω : α→Bool) : List α→Option α
  | [] => none
  | a::L => if ω a then some a else stickChoice ω L

omit [DecidableEq α] in
theorem stick_choice_reads (L : List α) {ω σ : α→Bool}
    (agree : ∀ a∈L,ω a=σ a) : stickChoice ω L=stickChoice σ L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [stickChoice,agree a (List.mem_cons_self ..),
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

theorem stick_suffix_law (L : List α) (w : α→Rat) (pos : ∀ a∈L,0≤w a)
    (x : α) : 0≤stickProb w L x ∧ stickProb w L x≤1 := by
  induction L with
  | nil => exact ⟨by change 0≤(0:Rat); decide,by change (0:Rat)≤1; decide⟩
  | cons a L ih =>
    by_cases E : x=a
    · rw [stickProb,ite_eq_left E]
      split
      · rename_i m0
        have a0 := pos a (List.mem_cons_self ..)
        have r0 : 0≤(stickMass (a::L) w)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr m0)
        have h := one_mem_le_sum (a::L) w pos (List.mem_cons_self ..)
        have q := Rat.mul_le_mul_of_nonneg_right h r0
        rw [show ((a::L).map w).sum=stickMass (a::L) w from rfl,
          Rat.mul_inv_cancel _ (Rat.ne_of_gt m0)] at q
        exact ⟨Rat.mul_nonneg a0 r0,q⟩
      · exact ⟨by decide,by decide⟩
    · rw [stickProb,ite_eq_right E]
      exact ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))

theorem expectation_prob_on_list (L : List α) (p q : α→Rat)
    (same : ∀ x∈L,p x=q x) (F : (α→Bool)→Rat) :
    expectation p L F=expectation q L F := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih =>
    simp only [expectation,same a (List.mem_cons_self ..),
      ih (fun x hx => same x (List.mem_cons_of_mem _ hx))]

private theorem stickChoice_none_unchanged {w : α→Rat} {L : List α} {a : α} (na : a∉L)
    (x : α) (b : Bool) : expectation (stickProb w (a::L)) L
      (fun ω => indicator (decide (stickChoice (put ω a b) L=some x)))=
      expectation (stickProb w L) L (fun ω => indicator (decide (stickChoice ω L=some x))) := by
  have eq : (fun ω => indicator (decide (stickChoice (put ω a b) L=some x)))=
      fun ω => indicator (decide (stickChoice ω L=some x)) := by
    funext ω
    rw [stick_choice_reads L (fun y hy => put_other (x := y) (a := a) b (fun e : y=a => na (e ▸ hy)))]
  rw [eq]
  exact expectation_prob_on_list L _ _ (fun y hy => by
    rw [stickProb,ite_eq_right (fun e : y=a => na (e ▸ hy))]) _

/-- A finite exact categorical sample using the same Bernoulli
experiment as the rest of the bulk proof. The scaled statement also
covers zero-mass suffixes without dividing by zero. -/
theorem stick_choice_mean (L : List α) (nd : L.Nodup) (w : α→Rat) (pos : ∀ a∈L,0≤w a)
    (x : α) :
    stickMass L w*expectation (stickProb w L) L (fun ω => indicator (decide (stickChoice ω L=some x)))=
      if x∈L then w x else 0 := by
  induction L with
  | nil =>
    change (0:Rat)*_=0
    exact Rat.zero_mul _
  | cons a L ih =>
    let s := stickMass (a::L) w
    let t := stickMass L w
    have e : s=w a+t := rfl
    have s0 : 0≤s := sum_nonneg _ _ pos
    have w0 : 0≤w a := pos a (List.mem_cons_self ..)
    have t0 : 0≤t := sum_nonneg _ _ (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    have E := ih (List.nodup_cons.mp nd).2 (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    by_cases z : s=0
    · have wZ (y : α) (hy : y∈a::L) : w y=0 := by
        have h := one_mem_le_sum (a::L) w pos hy
        have p := pos y hy
        change w y≤s at h
        grind
      change s*_=_
      rw [z,Rat.zero_mul]
      split
      · rename_i y
        exact (wZ x y).symm
      · rfl
    · have sP : 0<s := Rat.lt_of_le_of_ne s0 (fun h => z h.symm)
      let prob := stickProb w (a::L) a
      have pEq : prob=w a/s := by
        dsimp [prob,stickProb,s]
        rw [ite_eq_left sP,ite_eq_left rfl]
      have qEq : s*prob=w a := by
        rw [pEq,Rat.mul_comm]
        exact Rat.div_mul_cancel (a := w a) z
      have neg : s*(1-prob)=t := by grind
      have drop : (fun ω => indicator (decide (stickChoice (put ω a false) (a::L)=some x)))=
          fun ω => indicator (decide (stickChoice (put ω a false) L=some x)) := by
        funext ω
        simp only [stickChoice,put_same,Bool.false_eq_true,ite_false]
      have yes : (fun ω => indicator (decide (stickChoice (put ω a true) (a::L)=some x)))=
          fun _ => indicator (decide (a=x)) := by
        funext ω
        simp only [stickChoice,put_same,ite_true,Option.some.injEq]
      rw [expectation,drop,yes,exp_const,stickChoice_none_unchanged (List.nodup_cons.mp nd).1]
      change s*((1-prob)*_+prob*_) = _
      rw [Rat.mul_add,←Rat.mul_assoc,neg,←Rat.mul_assoc,qEq,E]
      by_cases h : x=a
      · subst x
        rw [ite_eq_right (List.nodup_cons.mp nd).1]
        simp [indicator,Rat.mul_one,Rat.zero_add]
      · have ne : a≠x := fun e => h e.symm
        simp [indicator,h,ne,Rat.mul_zero,Rat.add_zero]

end BHPT.Coins
