module
public import BHPT.PathCaseMultiplicityTrace

@[expose] public section

/-! A final accepted ordinary placement supplies a concrete dated
guard chart via its true transition. Previously accepted coordinates
cannot be charged a second time. -/
namespace BHPT.PathCase
open Coins Nibble
variable {S : Type}
def pairAt (H : List S) (j : Nat) : Option (S×S) :=
  (H[j]?).bind fun x=>(H[j+1]?).map (Prod.mk x)

theorem passes_local (T : List (S→S→Bool)) (H : List S) :
    passes T H=true ↔ ∀ n t,T[n]?=some t→(pairAt H n).any (fun z=>t z.1 z.2)=true := by
  induction T generalizing H with
  | nil => simp [passes]
  | cons a A ih =>
    cases H with
    | nil =>
      constructor
      · simp [passes]
      · intro h
        exact h 0 a rfl
    | cons x H =>
      cases H with
      | nil =>
        constructor
        · simp [passes]
        · intro h
          exact h 0 a rfl
      | cons y H =>
        rw [passes,Bool.and_eq_true_iff,ih]
        constructor
        · rintro ⟨h,k⟩ n t ht
          cases n with
          | zero =>
            have e : a=t := Option.some.inj ht
            subst t
            exact h
          | succ n =>
            exact k n t ht
        · intro h
          exact ⟨h 0 a rfl,fun n t ht=>h (n+1) t ht⟩

variable {v m : Nat} {G : Hypergraph v m}

theorem occurrence_at (A : List (Fin m)) (H : List (History G)) (n : Nat) :
    traceUse A H n=(pairAt H n).any (fun z=>historyRead z.1 z.2 [A]) := by
  induction n generalizing H with
  | zero =>
    cases H with
    | nil => rfl
    | cons a H => cases H <;> rfl
  | succ n ih =>
    cases H with
    | nil => rfl
    | cons a H => simpa only [traceUse,pairAt,List.getElem?_cons_succ] using ih H

namespace CalibratedHistorySpec
variable {ι : Type} {J B N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {s lam r u t rb tb : Rat}
    (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)

theorem dated_cover {k : Nat} {q : Rat} (q0 : 0≤q) (D : C.DemandBook k q)
    (H : List (History G)) (passed : passes (C.steps.map BoundedStep.guard) H=true)
    (dates : List (Fin J)) (len : dates.length=k)
    (reads : ∀ day,∀ g∈datePlaces dates len day,traceUse (D.coordinates g) H day.val=true) :
    passes ((C.datedSteps q0 D dates len).map BoundedStep.guard) H=true := by
  apply (passes_local _ _).mpr
  intro n f fn
  have n' : n<J := by
    have a := List.getElem?_eq_some_iff.mp fn |>.1
    simpa [datedSteps] using a
  let i : Fin J := ⟨n,n'⟩
  have fs : f=(ScheduledProposal.kernel q0 (C.dated D dates len i)).guard := by
    have e := List.getElem?_eq_some_iff.mp fn |>.2
    symm
    simpa [datedSteps,i,List.getElem_map] using e
  have old : (pairAt H n).any (fun z=>(C.stockStep i).guard z.1 z.2)=true := by
    apply (passes_local _ _).mp passed n
    unfold steps
    rw [List.getElem?_map,List.getElem?_map,
      List.getElem?_eq_getElem (show n<(List.finRange J).length by simpa using n'),
      List.getElem_finRange]
    rfl
  generalize h : pairAt H n=p at old ⊢
  cases p with
  | none => cases old
  | some z =>
    obtain ⟨H₁,H₂⟩ := z
    have token : C.admissible i H₁ H₂=true := (Bool.and_eq_true_iff.mp old).2
    have active (g : Fin k) (hg : g∈datePlaces dates len i) :
        historyRead H₁ H₂ [D.coordinates g]=true := by
      have e := reads i g hg
      rw [occurrence_at,h] at e
      exact e
    rw [fs]
    change historyRead H₁ H₂ ((datePlaces dates len i).map D.coordinates) &&
      C.admissible i H₁ H₂=true
    simp only [token,decide_true,Bool.and_true]
    cases past : H₂.2 with
    | nil =>
      have e : historyRead H₁ H₂ []=true := (Bool.and_eq_true_iff.mp old).1
      unfold historyRead at e
      rw [past] at e
      contradiction
    | cons ω rest =>
      unfold historyRead
      rw [past]
      apply List.all_eq_true.mpr
      intro A ha
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      have e := active g hg
      unfold historyRead at e
      rw [past] at e
      exact (Bool.and_eq_true_iff.mp e).1

end CalibratedHistorySpec
end BHPT.PathCase
