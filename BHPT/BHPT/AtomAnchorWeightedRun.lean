module
public import BHPT.AtomAnchorPointwise

@[expose] public section

/-! Finite conditional execution using the actual paid branch for
every positive label. A deterministic original schedule is made
from remaining guest counts; it does not inspect the color tape. -/
namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}

def todoBalance (P : FamilyAnchorState D v O E) (W : List (Fin g)) : Prop :=
  ∀ i,(P.A i).1+Binary.load W id i=(D i).newOrder.length

def todo (P : FamilyAnchorState D v O E) : List (Fin g) :=
  Orientation.stock (fun i => (D i).newOrder.length-(P.A i).1)

theorem todo_balanced (P : FamilyAnchorState D v O E) : P.todoBalance P.todo := by
  intro i
  unfold todo
  rw [Orientation.stock_load]
  exact Nat.add_sub_of_le (P.bounded i)

theorem todo_empty (P : FamilyAnchorState D v O E) (h : P.todoBalance []) : P.done := by
  intro i
  simpa [Binary.load,Binary.count] using h i

theorem todo_has_next (P : FamilyAnchorState D v O E) {i W} (h : P.todoBalance (i::W)) :
    (P.A i).1<(D i).newOrder.length := by
  have e := h i
  simp [Binary.load,Binary.count] at e
  omega

theorem todo_balance_step (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {W} (h : P.todoBalance (i::W))
    {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge) :
    (P.advance good i R).todoBalance W := by
  intro j
  have e := h j
  have step := congrFun (P.slot_depth_step good i R) j
  rw [step]
  unfold SmallCore.bump
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    simpa [Binary.load,Binary.count,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
  · simp only [ite_eq_right (Ne.symm he),Nat.add_zero]
    simpa [Binary.load,Binary.count,(Ne.symm he)] using e

/-- The tree of all positive paid choices under the given normalized
law. Every leaf is already a source installation on the original
guest IDs, with two separate verified ledgers. -/
inductive NativeAnchorRun (good : D.Sound) (cap : Rat) :
    NativeAnchorState D v O E→List (Fin g)→Type where
  | finish (A : NativeAnchorState D v O E) (done : A.cur.done) :
      NativeAnchorRun good cap A []
  | draw (A : NativeAnchorState D v O E) (i : Fin g) (W : List (Fin g))
      (hk : (A.cur.A i).1<(D i).newOrder.length)
      (row : A.cur.AnchorRow i hk cap)
      (next : ∀ u,∀ h : 0<row.mass u,NativeAnchorRun good cap (A.next good i row u h) W) :
      NativeAnchorRun good cap A (i::W)

theorem NativeAnchorRun.produce (good : D.Sound) (cap : Rat)
    (Inv : NativeAnchorState D v O E→Prop)
    (rows : ∀ A,Inv A→∀ i,∀ (hk : (A.cur.A i).1<(D i).newOrder.length),
      ∃ row : A.cur.AnchorRow i hk cap,∀ u,∀ h : 0<row.mass u,Inv (A.next good i row u h)) :
    ∀ W A,Inv A→A.cur.todoBalance W→Nonempty (NativeAnchorRun good cap A W) := by
  intro W
  induction W with
  | nil => exact fun A _ stock => ⟨.finish A (A.cur.todo_empty stock)⟩
  | cons i W ih =>
    intro A legal stock
    let hk := A.cur.todo_has_next stock
    obtain ⟨row,lr⟩ := rows A legal i hk
    have next u (h : 0<row.mass u) :=
      ih (A.next good i row u h) (lr u h) (A.cur.todo_balance_step good i stock (row.paid u h).val)
    exact ⟨.draw A i W hk row (fun u h => Classical.choice (next u h))⟩

namespace NativeAnchorRun
variable {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}

abbrev Test (D : AtomDecomposition F K) (v : Nat)
    (O : Fin g→List (Fin v)) (E : List (Edge v)) :=
  NativeAnchorState D v O E→Trace v→Rat

/-- Exact rational weighted expectation on native runs. Invalid
records have no probability and generate no fictitious payoff. -/
def mean : ∀ {B : NativeAnchorState D v O E} {S : List (Fin g)},
    NativeAnchorRun good p B S→Test D v O E→Rat
  | _,_,.finish A _, f => f A []
  | _,_,.draw _ _ _ _ row next, f =>
      anchorSum fun u => if h : 0<row.mass u then
        row.mass u*mean (next u h) (fun P tr => f P (u::tr)) else 0

theorem mean_one (R : NativeAnchorRun good p A W) :
    R.mean (fun _ _ => 1)=1 := by
  induction R with
  | finish => rfl
  | draw A i W hk row next ih =>
    have eq : (fun u => if h : 0<row.mass u then row.mass u*(next u h).mean (fun _ _ => 1) else 0)=row.mass := by
      funext u
      by_cases h : 0<row.mass u
      · rw [dite_eq_left h,ih u h,Rat.mul_one]
      · rw [dite_eq_right h]
        exact Rat.le_antisymm (row.bounds u).1 (Rat.not_lt.mp h)
    change anchorSum _=1
    rw [eq]
    exact row.total

theorem mean_le (R : NativeAnchorRun good p A W) (f h : Test D v O E)
    (point : ∀ P,P.cur.done→∀ tr,f P tr≤h P tr) :
    R.mean f≤R.mean h := by
  induction R generalizing f h with
  | finish B done => exact point B done []
  | draw B i W hk row next ih =>
    simp only [mean,anchorSum]
    apply rat_sum_map_le
    intro u _
    by_cases pos : 0<row.mass u
    · rw [dite_eq_left pos,dite_eq_left pos]
      exact Rat.mul_le_mul_of_nonneg_left
        (ih u pos _ _ (fun P d tr => point P d (u::tr))) (row.bounds u).1
    · rw [dite_eq_right pos,dite_eq_right pos]
      exact Rat.le_refl

theorem mean_nonneg (R : NativeAnchorRun good p A W) (f : Test D v O E)
    (point : ∀ P,P.cur.done→∀ tr,0≤f P tr) : 0≤R.mean f := by
  have zz : R.mean (fun _ _ => 0)=0 := by
    induction R with
    | finish => rfl
    | draw B i W hk row next ih =>
      change anchorSum _=0
      have eq : (fun u => if h : 0<row.mass u then row.mass u*(next u h).mean (fun _ _ => 0) else 0)=fun _=>0 := by
        funext u
        by_cases h : 0<row.mass u
        · rw [dite_eq_left h,ih u h,Rat.mul_zero]
        · rw [dite_eq_right h]
      rw [eq,anchorSum,rat_sum_const,Rat.mul_zero]
  rw [← zz]
  exact R.mean_le _ _ point

theorem positive_terminal (R : NativeAnchorRun good p A W) (f : Test D v O E)
    (pos : 0<R.mean f) : ∃ P,P.cur.done ∧ ∃ tr,tr.length=W.length ∧ 0<f P tr := by
  induction R generalizing f with
  | finish B done => exact ⟨B,done,[],rfl,pos⟩
  | draw B i W hk row next ih =>
    let test u := fun P tr => f P (u::tr)
    have existsGood : ∃ u,∃ h : 0<row.mass u,0<(next u h).mean (test u) := by
      by_cases yes : ∃ u,∃ h : 0<row.mass u,0<(next u h).mean (test u)
      · exact yes
      · have no : (NativeAnchorRun.draw B i W hk row next).mean f≤0 := by
          change anchorSum _≤0
          have cut := rat_sum_map_le (List.finRange v) (fun u => if h : 0<row.mass u then
            row.mass u*(next u h).mean (test u) else 0) (fun _ => 0) (fun u _ => by
              split
              · rename_i h
                have t := Rat.not_lt.mp (fun hp => yes ⟨u,h,hp⟩)
                simpa only [Rat.mul_zero] using Rat.mul_le_mul_of_nonneg_left t (row.bounds u).1
              · exact Rat.le_refl)
          rw [rat_sum_const,Rat.mul_zero] at cut
          exact cut
        exact False.elim ((Rat.not_lt.mpr no) pos)
    obtain ⟨u,m,hit⟩ := existsGood
    obtain ⟨P,done,tr,l,h⟩ := ih u m (test u) hit
    exact ⟨P,done,u::tr,by simp [l],h⟩

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState
