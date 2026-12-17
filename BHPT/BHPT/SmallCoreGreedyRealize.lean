module
public import BHPT.SmallCoreGreedyUpper

@[expose] public section

/-! Actual least-load choices on arbitrary physical placement states.
A state's eligibility lists may depend on its full embedding and edge
ledger, not just on its abstract weight totals. -/
namespace BHPT.SmallCore.RegularGreedy

theorem finite_minimum (A : List α) (nonempty : 0<A.length) (w : α→Nat) :
    ∃ a∈A,∀ y∈A,w a≤w y := by
  induction A with
  | nil => simp at nonempty
  | cons a A ih =>
    by_cases empty : A=[]
    · subst A
      exact ⟨a,List.mem_cons_self,fun y m => by
        rw [List.mem_singleton.mp m]
        exact Nat.le_refl _⟩
    · have pos : 0<A.length := by
        cases A with
        | nil => exact False.elim (empty rfl)
        | cons t T => simp
      obtain ⟨b,bm,cap⟩ := ih pos
      by_cases ab : w a≤w b
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro y ym
        rcases List.mem_cons.mp ym with e | ym
        · rw [e]
          exact Nat.le_refl _
        · exact Nat.le_trans ab (cap y ym)
      · refine ⟨b,List.mem_cons_of_mem _ bm,?_⟩
        intro y ym
        rcases List.mem_cons.mp ym with e | ym
        · rw [e]
          omega
        · exact cap y ym

structure Placement (σ τ : Type) (q : Nat) where
  load : σ→Fin q→Nat
  weight : τ→Nat
  choices : σ→τ→List (Fin q)
  assign : (s : σ)→(t : τ)→{x // x∈choices s t}→σ
  update_law : ∀ s t (x : {x // x∈choices s t}),
    load (assign s t x)=update (load s) ⟨x.val,weight t,choices s t⟩

namespace Placement
variable {σ τ : Type} {q : Nat} (P : Placement σ τ q)

inductive NativeTrace : σ→List τ→List (Move q)→σ→Prop
  | finish (s) : NativeTrace s [] [] s
  | step (s : σ) (t : τ) (T : List τ)
      (x : {x // x∈P.choices s t}) (L : List (Move q)) (last : σ)
      (min : ∀ y∈P.choices s t,P.load s x.val≤P.load s y) :
      NativeTrace (P.assign s t x) T L last →
      NativeTrace s (t::T) (⟨x.val,P.weight t,P.choices s t⟩::L) last

theorem NativeTrace.actual {s : σ} {T : List τ} {L : List (Move q)} {last : σ}
    (h : P.NativeTrace s T L last) :
    Legal (P.load s) L ∧ P.load last=final (P.load s) L ∧
      L.map Move.weight=T.map P.weight := by
  induction h with
  | finish s => exact ⟨.done _,rfl,rfl⟩
  | step s t T x L last min rest ih =>
    have same := P.update_law s t x
    rw [same] at ih
    exact ⟨.step _ _ _ x.property min ih.1,ih.2.1,by
      simp only [List.map_cons,ih.2.2]⟩

/-- Supply only the true state invariant and legal list guarantee.
The greedy choices and every physical transition are constructed. -/
theorem make (I : σ→Prop)
    (room : ∀ s t,I s→0<(P.choices s t).length)
    (preserves : ∀ (s : σ) (t : τ) (x : {x // x∈P.choices s t}),
      I s→(∀ y∈P.choices s t,P.load s x.val≤P.load s y)→I (P.assign s t x))
    (s : σ) (T : List τ) (start : I s) :
    ∃ L last,P.NativeTrace s T L last ∧ I last := by
  induction T generalizing s with
  | nil => exact ⟨[],s,.finish _,start⟩
  | cons t T ih =>
    obtain ⟨x,xm,min⟩ := finite_minimum (P.choices s t) (room s t start) (P.load s)
    let c : {x // x∈P.choices s t} := ⟨x,xm⟩
    obtain ⟨L,last,legal,stop⟩ := ih (P.assign s t c) (preserves s t c start min)
    exact ⟨⟨x,P.weight t,P.choices s t⟩::L,last,.step _ _ _ c _ _ min legal,stop⟩

end Placement
end BHPT.SmallCore.RegularGreedy
