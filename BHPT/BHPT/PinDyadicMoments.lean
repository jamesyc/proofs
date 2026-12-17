module
public import BHPT.PinDyadicSeed

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins
variable {l r m : Nat}

def Stays {lines : Fin m→PinColor.Line l r} (T : StableMatching lines)
    (scope : Fin m→Bool) : Prop := ∀ x,T.mask x=true→scope x=true

theorem join_stays {lines : Fin m→PinColor.Line l r} {A B : StableMatching lines}
    {a b : Fin m→Bool} (HA : Stays A a) (HB : Stays B b) (ω : MergeAddress m→Bool) (d : Nat) :
    Stays (stableTagged A B ω d) (mergeStock a b) := by
  intro x h
  have hh := stable_merge_subset _ _ _ _ _ h
  rcases Bool.or_eq_true_iff.mp hh with xA|xB
  · simp only [mergeStock,HA x xA,Bool.true_or]
  · simp only [mergeStock,HB x xB,Bool.or_true]

/-- This is an actual nested finite experiment: both child matchings
are fixed before the fresh root deletion/class coins are read. -/
noncomputable def expectPlan {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (F : StableMatching lines→Rat) : Rat :=
  match P with
  | .leaf A => F A
  | .fork P Q _ =>
    expectPlan P s d (fun A => expectPlan Q s d (fun B =>
      expectation (taggedProb s) (mergeAddresses m) (fun w => F (stableTagged A B w d))))

theorem tagged_law (s : Rat) (s0 : 0≤s) (s1 : s≤1) (u : MergeAddress m) :
    0≤taggedProb s u ∧ taggedProb s u≤1 := by
  cases u with
  | inl a => exact ⟨s0,s1⟩
  | inr a =>
    change 0≤(1:Rat)/2 ∧ (1:Rat)/2≤1
    have c := Rat.mul_inv_cancel (2:Rat) (by decide)
    have e := Rat.le_of_lt (Rat.inv_pos.mpr (show 0<(2:Rat) from by decide))
    simp only [Rat.div_def,Rat.one_mul]
    exact ⟨e,by grind⟩

theorem expect_plan_mono {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (s0 : 0≤s) (s1 : s≤1) (d : Nat)
    {F G : StableMatching lines→Rat} (a : ∀ T,Stays T scope→F T≤G T) :
    expectPlan P s d F≤expectPlan P s d G := by
  induction P generalizing F G with
  | leaf A => exact a A (fun _ h => h)
  | @fork n p q P Q sep ihP ihQ =>
    unfold expectPlan
    apply ihP
    intro A HA
    apply ihQ
    intro B HB
    exact exp_mono (taggedProb s) (mergeAddresses m) (fun u _ => tagged_law s s0 s1 u) _ _
      (fun w => a (stableTagged A B w d) (join_stays HA HB w d))

theorem expect_plan_equal {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (s0 : 0≤s) (s1 : s≤1) (d : Nat)
    {F G : StableMatching lines→Rat} (a : ∀ T,Stays T scope→F T=G T) :
    expectPlan P s d F=expectPlan P s d G := by
  have l := expect_plan_mono P s s0 s1 d (F := F) (G := G) (fun T HT => by rw [a T HT]; exact Rat.le_refl)
  have r := expect_plan_mono P s s0 s1 d (F := G) (G := F) (fun T HT => by rw [a T HT]; exact Rat.le_refl)
  exact Rat.le_antisymm l r

theorem expect_plan_const {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (c : Rat) :
    expectPlan P s d (fun _ => c)=c := by
  induction P with
  | leaf A => rfl
  | @fork n p q P Q sep ihP ihQ =>
    simp only [expectPlan,exp_const,ihQ,ihP]

theorem expect_plan_add {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (F G : StableMatching lines→Rat) :
    expectPlan P s d (fun A => F A+G A)=expectPlan P s d F+expectPlan P s d G := by
  induction P generalizing F G with
  | leaf A => rfl
  | @fork n p q P Q sep ihP ihQ =>
    simp only [expectPlan,exp_add,ihQ,ihP]

theorem expect_plan_scale {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (c : Rat) (F : StableMatching lines→Rat) :
    expectPlan P s d (fun A => c*F A)=c*expectPlan P s d F := by
  induction P generalizing F with
  | leaf A => rfl
  | @fork n p q P Q sep ihP ihQ =>
    simp only [expectPlan,exp_scale,ihQ,ihP]

theorem union_indicator {a b : Bool} (h : a=true→b=false) :
    indicator (a||b)=indicator a+indicator b := by
  cases a <;> cases b
  · exact (Rat.add_zero (0:Rat)).symm
  · exact (Rat.zero_add (1:Rat)).symm
  · exact (Rat.add_zero (1:Rat)).symm
  · exact False.elim (Bool.noConfusion (h rfl))

theorem conditional_join_stock {lines : Fin m→PinColor.Line l r} {n : Nat} {a b : Fin m→Bool}
    (P : DyadicPlan lines n a) (Q : DyadicPlan lines n b)
    (sep : ∀ x,a x=true→b x=false) (s : Rat) (s0 : 0≤s) (s1 : s≤1) (d : Nat) (x : Fin m) :
    expectPlan P s d (fun A => expectPlan Q s d (fun B => indicator (joinedMask A B x)))=
      expectPlan P s d (fun A => indicator (A.mask x))+
        expectPlan Q s d (fun B => indicator (B.mask x)) := by
  have h : expectPlan P s d (fun A => expectPlan Q s d (fun B => indicator (joinedMask A B x)))=
      expectPlan P s d (fun A => expectPlan Q s d (fun B => indicator (A.mask x)+indicator (B.mask x))) := by
    apply expect_plan_equal P s s0 s1 d
    intro A HA
    apply expect_plan_equal Q s s0 s1 d
    intro B HB
    apply union_indicator
    intro hx
    cases hy : B.mask x
    · rfl
    · exact False.elim (Bool.noConfusion ((sep x (HA x hx)).symm.trans (HB x hy)))
  rw [h]
  simp only [expect_plan_add,expect_plan_const]

noncomputable def pinPresence {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (x : Fin m) : Rat :=
  expectPlan P s d (fun A => indicator (A.mask x))

/-- Pointwise retention through the actual hierarchy. The argument
integrates the conditional estimates at every realized pair of
matchings; it never multiplies unconditional marginal probabilities
of correlated intermediate masks. -/
theorem dyadic_pin_probability {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (s0 : 0≤s) (s1 : s≤1) (d : Nat)
    (lo : Rat) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (x : Fin m) :
    lo^n*indicator (scope x)≤pinPresence P s d x ∧
      pinPresence P s d x≤(((1:Rat)/2)*s)^n*indicator (scope x) := by
  let hi := ((1:Rat)/2)*s
  have hi0 : 0≤hi := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))) s0
  induction P with
  | leaf A => simp only [pinPresence,expectPlan,Rat.pow_zero,Rat.one_mul]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | @fork n a b P Q sep ihP ihQ =>
    let S (A B : StableMatching lines) := indicator (joinedMask A B x)
    let F (A B : StableMatching lines) :=
      expectation (taggedProb s) (mergeAddresses m) (fun w => indicator ((stableTagged A B w d).mask x))
    have bounds (A B : StableMatching lines) : lo*S A B≤F A B ∧ F A B≤hi*S A B := by
      change lo*S A B≤_ ∧ _≤hi*S A B
      have e : F A B=S A B*mergeProbability (stablePair A B) s x d := stable_merge_conditional_mean A B s d x
      rw [e]
      have q := actual_merge_interval (stablePair A B) s s0 s1 x d
      have x0 : 0≤S A B := by unfold S; cases joinedMask A B x <;> decide
      constructor
      · rw [Rat.mul_comm lo]
        exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans low q.1) x0
      · rw [Rat.mul_comm hi]
        exact Rat.mul_le_mul_of_nonneg_left q.2 x0
    have U1 := expect_plan_mono P s s0 s1 d (F := fun A => expectPlan Q s d (fun B => lo*S A B))
      (G := fun A => expectPlan Q s d (F A)) (fun A _ =>
        expect_plan_mono Q s s0 s1 d (fun B _ => (bounds A B).1))
    have U2 := expect_plan_mono P s s0 s1 d (F := fun A => expectPlan Q s d (F A))
      (G := fun A => expectPlan Q s d (fun B => hi*S A B)) (fun A _ =>
        expect_plan_mono Q s s0 s1 d (fun B _ => (bounds A B).2))
    have J := conditional_join_stock P Q sep s s0 s1 d x
    change expectPlan P s d (fun A => expectPlan Q s d (S A))=pinPresence P s d x+pinPresence Q s d x at J
    rw [show (fun A => expectPlan Q s d (fun B => lo*S A B))=
          (fun A => lo*expectPlan Q s d (S A)) from funext (fun A => expect_plan_scale Q s d lo (S A)),
      expect_plan_scale,J] at U1
    rw [show (fun A => expectPlan Q s d (fun B => hi*S A B))=
          (fun A => hi*expectPlan Q s d (S A)) from funext (fun A => expect_plan_scale Q s d hi (S A)),
      expect_plan_scale,J] at U2
    have I : indicator (mergeStock a b x)=indicator (a x)+indicator (b x) := union_indicator (sep x)
    have L1 := Coins.rat_add_le ihP.1 ihQ.1
    have L2 := Coins.rat_add_le ihP.2 ihQ.2
    rw [←Rat.mul_add,←I] at L1 L2
    have lo' := Rat.mul_le_mul_of_nonneg_left L1 lo0
    have hi' := Rat.mul_le_mul_of_nonneg_left L2 hi0
    have c1 : lo*(lo^n*indicator (mergeStock a b x))=lo^(n+1)*indicator (mergeStock a b x) := by
      rw [Rat.pow_succ,←Rat.mul_assoc,Rat.mul_comm lo (lo^n)]
    have c2 : hi*(hi^n*indicator (mergeStock a b x))=hi^(n+1)*indicator (mergeStock a b x) := by
      rw [Rat.pow_succ,←Rat.mul_assoc,Rat.mul_comm hi (hi^n)]
    rw [c1] at lo'
    rw [c2] at hi'
    exact ⟨Rat.le_trans lo' U1,Rat.le_trans U2 hi'⟩

end BHPT.AtomPrep.PinMerge
