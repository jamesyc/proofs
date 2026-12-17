module
public import BHPT.SmallCoreAssistedGeometry

@[expose] public section

namespace BHPT.SmallCore.Assisted
open ForestRun

def inPalette (Q : List (Fin w)) : {n : Nat}→ForestRun w n→Prop
  | _, .finished => True
  | _, .draw L _ _ next => L⊆Q ∧ ∀ a,inPalette Q (next a)

theorem at_each_history {B : Graph w} {E : List (Edge w)} {Q : List (Fin w)}
    (R : ForestRun w n) (t : Test (Fin w)) (base : ∀ x∈Q,∀ y∈Q,x≠y→B.Adj x y)
    (inside : t.heads⊆Q) (floor : Nat) (floorOK : R.enough floor)
    (inQ : inPalette Q R) (paid : 10*(incompat E t).length≤9*floor) :
    enoughHits (compatible (debitForest B E) Q t) R := by
  induction R with
  | finished => trivial
  | draw L pos nd next ih =>
    have cut := floorOK.1
    exact ⟨compatibility_rate inside base nd pos inQ.1 (by omega),
      fun a => ih a (floorOK.2 a) (inQ.2 a)⟩

theorem reached_in_palette {R : ForestRun w n} {Q tr : List (Fin w)}
    (good : inPalette Q R) (done : R.Reached tr) : tr⊆Q := by
  induction done with
  | finish => simp
  | @step n A pos nd next a tr reached ih =>
    intro y ym
    exact (List.mem_cons.mp ym).elim (fun h => h.symm ▸ good.1 a.property)
      (fun h => ih (good.2 a) h)

open Classical in
/-- Choose one actual placement whose successful tests are expressed
as original-center capacities for direct use by pay_assisted. -/
theorem choose_actual_centers {B H : Graph w} {E : List (Edge w)} {Q : List (Fin w)}
    {T : Tree} {live : List (Fin T.order)} {n : Nat}
    (R : ForestRun w n) (tests : List (Test (Fin w))) (C : List (Fin T.order))
    (cap : Fin T.order→Nat) (L q floor : Nat) (L0 : 0<L)
    (length : C.length=n) (room : R.enough floor) (palette : inPalette Q R)
    (witness : ∀ tr,R.Reached tr→
      ∃ P : PartialEmbedding T.graph H live,C.map P.image=tr)
    (each : ∀ b∈C,cap b≤L) (supply : 1000*q≤(C.map cap).sum) (number : tests.length≤q)
    (full : ∀ x∈Q,∀ y∈Q,x≠y→B.Adj x y)
    (inside : ∀ t∈tests,t.heads⊆Q) (fee : ∀ t∈tests,10*(incompat E t).length≤9*floor) :
    ∃ P : PartialEmbedding T.graph H live, ∃ tr, R.Reached tr ∧ C.map P.image=tr ∧
      let score (t : Test (Fin w)) := mass C
        (fun u => if (∀ y∈t.heads,(debitForest B E).Adj (P.image u) y) then cap u else 0)
      (((tests.filter (fun t => decide (score t<3*q))).length:Nat):Rat)<(L:Rat)/10 := by
  obtain ⟨tr,legal,pass⟩ := paper_probe_choice R tests
    (compatible (debitForest B E) Q) (C.map cap) (by simpa only [List.length_map] using length)
    (fun t hm => at_each_history R t full (inside t hm) floor room palette (fee t hm))
    L L0 (fun b hm => by
      obtain ⟨u,um,rfl⟩ := List.mem_map.mp hm
      exact each u um) q supply number
  obtain ⟨P,agree⟩ := witness tr legal
  refine ⟨P,tr,legal,agree,?_⟩
  have sub : C.map P.image⊆Q := agree.symm ▸ reached_in_palette palette legal
  have eq (t : Test (Fin w)) :
      weightedHits (compatible (debitForest B E) Q t) (C.map cap) tr =
        mass C (fun u => if (∀ y∈t.heads,(debitForest B E).Adj (P.image u) y) then cap u else 0) := by
    rw [←agree]
    exact hits_reading T live P C sub cap t
  rw [List.filter_congr (fun t _ => by rw [eq t])] at pass
  exact pass

end BHPT.SmallCore.Assisted
