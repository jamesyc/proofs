module
public import BHPT.AtomDecompAKerase

@[expose] public section

/-! Noninterference is stable under conditioning a prescribed
external parent and under appending a fresh unconditioned root. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat} {p : Rat} {m : Flags} {R : List (RevealStep v p)}

theorem Same.snoc {s t : Trace v} (e : Same m s t) (u : Fin v) :
    Same m (s++[u]) (t++[u]) := by
  constructor
  · simp only [List.length_append,e.1]
  intro i h
  by_cases l : i<s.length
  · rw [List.getElem?_append_left l,List.getElem?_append_left (e.1 ▸ l)]
    exact e.2 i h
  have k : t.length≤i := by rw [←e.1];omega
  rw [List.getElem?_append_right (Nat.le_of_not_lt l),List.getElem?_append_right k,e.1]

theorem Safe.condition (safe : Safe m R) (u : Fin v) : Safe m (behindRoot R u) := by
  induction R generalizing m with
  | nil => trivial
  | cons A R ih =>
    rw [Safe] at safe
    exact ⟨fun y s t e => safe.1 y _ _ (e.snoc u),ih safe.2⟩

theorem Safe.snoc (safe : Safe m R) (A : RevealStep v p)
    (constant : ∀ s t y,A.mass s y=A.mass t y) : Safe m (R++[A]) := by
  induction R generalizing m with
  | nil => exact ⟨fun y s t _ => constant s t y,trivial⟩
  | cons A R ih =>
    rw [Safe] at safe
    exact ⟨safe.1,ih safe.2⟩

theorem Safe.push {E : EdgeLaw v} (B : TrialBounds E p) (b : Bool) (k : Nat)
    (parent : later m k=false) (tail : Safe (later m) R) :
    Safe m (childKernel E B b k::R) := by
  refine ⟨?_,tail⟩
  intro y s t e
  dsimp only [childKernel,childTrial]
  rw [e.2 k parent]

end BHPT.AtomPrep.Spur
