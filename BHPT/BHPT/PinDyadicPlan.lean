module
public import BHPT.PinMergeStable

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {l r m : Nat}

def mergeStock (A B : Fin m→Bool) (x : Fin m) : Bool := A x || B x

/-- Every initial copy belongs to exactly one dyadic leaf. Its stable
index is retained when other copies disappear in intermediate layers. -/
inductive DyadicPlan (lines : Fin m→PinColor.Line l r) : Nat→(Fin m→Bool)→Type
  | leaf (A : StableMatching lines) : DyadicPlan lines 0 A.mask
  | fork {n : Nat} {a b : Fin m→Bool} (P : DyadicPlan lines n a) (Q : DyadicPlan lines n b)
      (distinct : ∀ x,a x=true→b x=false) : DyadicPlan lines (n+1) (mergeStock a b)

abbrev TreeCoins (m : Nat) := List Bool→MergeAddress m→Bool

noncomputable def executePlan {lines : Fin m→PinColor.Line l r} {depth : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines depth scope) (Ω : TreeCoins m) (d : Nat) : StableMatching lines :=
  match P with
  | .leaf A => A
  | .fork P Q _ =>
    stableTagged (executePlan P (fun a => Ω (false::a)) d)
      (executePlan Q (fun a => Ω (true::a)) d) (Ω []) d

theorem execute_stays_in_scope {lines : Fin m→PinColor.Line l r} {depth : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines depth scope) (Ω : TreeCoins m) (d : Nat) {x : Fin m}
    (selected : (executePlan P Ω d).mask x=true) : scope x=true := by
  induction P generalizing Ω with
  | leaf A => exact selected
  | @fork n a b P Q sep ihA ihB =>
    have S := stable_merge_subset _ _ _ _ _ selected
    rcases Bool.or_eq_true_iff.mp S with h|h
    · have k := ihA (fun p => Ω (false::p)) h
      simp only [mergeStock,k,Bool.true_or]
    · have k := ihB (fun p => Ω (true::p)) h
      simp only [mergeStock,k,Bool.or_true]

theorem walk_join {R : α→α→Prop} {x y z : α} {A B : List α}
    (p : Trajectory R x y A) (q : Trajectory R y z B) : Trajectory R x z (A++B) := by
  induction A generalizing x with
  | nil =>
    have e : x=y := p
    subst x
    exact q
  | cons t A ih => exact ⟨p.1,ih p.2⟩

theorem radius_join {R : α→α→Prop} {x y z : α} {a b : Nat}
    (p : Within R a x y) (q : Within R b y z) : Within R (a+b) x z := by
  obtain ⟨A,ap,alen⟩ := p
  obtain ⟨B,bp,blen⟩ := q
  exact ⟨A++B,walk_join ap bp,by rw [List.length_append]; omega⟩

/-- The causal cone grows linearly in the number of merge levels.
Both input matchings may change in other parts of the ground graph. -/
theorem execute_level_local {lines : Fin m→PinColor.Line l r} {depth : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines depth scope) {Ω Ω' : TreeCoins m} (d : Nat) (x : Fin m)
    (agree : ∀ (a : List Bool) (y : Fin m),
       a.length<depth→Within (possibleClash lines) (depth*(d+1)) x y→
       ∀ t : Bool,Ω a (if t then .inr y else .inl y)=Ω' a (if t then .inr y else .inl y)) :
    (executePlan P Ω d).mask x=(executePlan P Ω' d).mask x := by
  induction P generalizing Ω Ω' x with
  | leaf A => rfl
  | @fork n a b P Q sep ihP ihQ =>
    let A := executePlan P (fun p => Ω (false::p)) d
    let B := executePlan Q (fun p => Ω (true::p)) d
    let A' := executePlan P (fun p => Ω' (false::p)) d
    let B' := executePlan Q (fun p => Ω' (true::p)) d
    let U := possibleClash lines
    have small {u : Fin m} (loc : Within U (d+1) x u) : Within U ((n+1)*(d+1)) x u := by
      obtain ⟨L,p,h⟩ := loc
      exact ⟨L,p,by rw [Nat.succ_mul]; omega⟩
    have localEq (y : Fin m) (loc : Within U (d+1) x y) : A.mask y=A'.mask y ∧ B.mask y=B'.mask y := by
      constructor
      · apply ihP
        intro p z plen hz t
        have len := radius_join loc hz
        rw [Nat.add_comm,←Nat.succ_mul] at len
        exact agree (false::p) z (by simp only [List.length_cons]; omega) len t
      · apply ihQ
        intro p z plen hz t
        have len := radius_join loc hz
        rw [Nat.add_comm,←Nat.succ_mul] at len
        exact agree (true::p) z (by simp only [List.length_cons]; omega) len t
    have union (y : Fin m) (loc : Within U (d+1) x y) : joinedMask A B y=joinedMask A' B' y := by
      unfold joinedMask
      rw [(localEq y loc).1,(localEq y loc).2]
    have S0 := radius_self U (d+1) x
    have S := dynamic_round_reads (stablePair A B) (stablePair A' B') U
      (fun h => ((stable_clash A B).mp h).1) (fun h => ((stable_clash A' B').mp h).1) x d
      (fun a b ha hb => by rw [stable_clash,stable_clash,union a ha,union b hb])
      (localEq x S0).2
      (fun y hy => agree [] y (by simp) (small hy) false)
      (fun y hy => agree [] y (by simp) (small hy) true)
    change (joinedMask A B x && selected (stablePair A B) ((Ω []) ∘ Sum.inl) ((Ω []) ∘ Sum.inr) x d)
      = (joinedMask A' B' x && selected (stablePair A' B') ((Ω' []) ∘ Sum.inl) ((Ω' []) ∘ Sum.inr) x d)
    change selected (stablePair A B) ((Ω []) ∘ Sum.inl) ((Ω []) ∘ Sum.inr) x d=
      selected (stablePair A' B') ((Ω' []) ∘ Sum.inl) ((Ω' []) ∘ Sum.inr) x d at S
    rw [union x S0,S]

end BHPT.AtomPrep.PinMerge
