module
public import BHPT.PathCaseMultiplicityUnion
public import BHPT.PathCaseMultiplicityCheckedRound

@[expose] public section

/-! Adaptive survival lower bound along live histories. The round
has to preserve row invariants only at admitted states; probability
bounds at unreachable histories are not needed. -/
namespace BHPT.PathCase
open Coins Nibble
variable {S : Type}

theorem surviving_mass_floor_on (T : List (BoundedStep S))
    (s : S) (q : Rat) (q0 : 0≤q) (I : Nat→S→Prop) (k : Nat) (good : I k s)
    (floor : ∀ n (t : BoundedStep S),T[n]?=some t→∀ s,I (k+n) s→
      q≤((t.trial s).map (fun a=>if t.guard s a.1 then a.2 else 0)).sum)
    (stable : ∀ n (t : BoundedStep S),T[n]?=some t→∀ s,I (k+n) s→
      ∀ a∈t.trial s,t.guard s a.1=true→I (k+n+1) a.1) :
    q^T.length≤survivingMass T s := by
  induction T generalizing s k with
  | nil => simp [survivingMass]
  | cons t T ih =>
    have f := floor 0 t rfl s (by simpa using good)
    let g (z : S×Rat) := if t.guard s z.1 then z.2 else 0
    have e := rat_sum_map_le (t.trial s) (fun z=>q^T.length*g z)
      (fun z=>if t.guard s z.1 then z.2*survivingMass T z.1 else 0) (by
        intro z hz
        cases h : t.guard s z.1
        · simp [g,h,Rat.mul_zero]
        · have gz := stable 0 t rfl s (by simpa using good) z hz h
          have qz : q^T.length≤survivingMass T z.1 := by
            apply ih z.1 (k+1) (by simpa using gz)
            · intro n a ha y y0
              exact floor (n+1) a ha y (by simpa [Nat.add_assoc,Nat.add_comm 1 n] using y0)
            · intro n a ha y y0 x hx hx'
              have p := stable (n+1) a ha y (by simpa [Nat.add_assoc,Nat.add_comm 1 n] using y0) x hx hx'
              simpa [Nat.add_assoc,Nat.add_comm 1 n] using p
          simpa only [g,h,ite_true,Rat.mul_comm (q^T.length)] using
            (Rat.mul_le_mul_of_nonneg_left qz (t.nonnegative s z hz)))
    rw [rat_sum_map_scale] at e
    change q^(T.length+1)≤_
    rw [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left f (Rat.pow_nonneg q0)) e

theorem complement_mean {α : Type} [DecidableEq α] (p : α→Rat) (L : List α)
    (h : (α→Bool)→Bool) :
    expectation p L (fun ω=>indicator (!h ω))+
      expectation p L (fun ω=>indicator (h ω))=1 := by
  rw [←exp_add]
  have e : (fun ω=>indicator (!h ω)+indicator (h ω))=(fun _=>1) := by
    funext ω
    cases h ω <;> simp [indicator,Rat.add_zero,Rat.zero_add]
  rw [e,exp_const]

theorem surviving_round_floor {v m : Nat} {G : Hypergraph v m}
    (S : State G) (B N K : Nat) (B1 : 1≤B) (N2 : 2≤N)
    (rank : ∀ e,(G.support e).length=B)
    (s : Rat) (s0 : 0<s) (s1 : s≤1)
    (Rows : List (TrackedRow v m)) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (rNoise uNoise tNoise rBias tBias : Rat)
    (A : AtRound S B s ι Rows L T U N K rNoise uNoise tNoise rBias tBias) :
    let p := roundLaw S A.mark s
    1-1/(N:Rat) ≤ ((weightedTape p (addresses v m)).map fun e=>
      if !roundFail S p A.watch.watches e.1 then e.2 else 0).sum := by
  let p := roundLaw S A.mark s
  have fail := calibrated_round_failure S B N K B1 N2 rank s s0 s1 Rows L T U
    rNoise uNoise tNoise rBias tBias A
  dsimp only at fail ⊢
  rw [weighted_tape_guard p (addresses v m) (fun ω=> !roundFail S p A.watch.watches ω)]
  have all := complement_mean p (addresses v m) (roundFail S p A.watch.watches)
  grind

end BHPT.PathCase
