module
public import BHPT.AtomDecompPcost

@[expose] public section

/-! Propagate charges at a whole list of anchor sites through
the old-to-new schedule's actual predecessor relation. This works
also at zero steps and keeps multiplicities at all positive depths. -/
namespace BHPT.AtomPrep
open Decomp

namespace Tariff
variable {α β γ : Type} [DecidableEq β]

theorem transit [DecidableEq γ] (U : List β) (d : U.Nodup)
    (J : List α) (f : α→Nat) (bill : α→List β) (good : ∀ a∈J,bill a⊆U)
    (walk : β→List γ) :
    issue J f (fun a => (bill a).flatMap walk) =
      issue U (issue J f bill) walk := by
  funext x
  have e := receipts U d J f bill good (fun z => (walk z).countP fun y => decide (y=x))
  simpa only [issue,List.countP_flatMap,Function.comp_def] using e.symm

theorem issue_mono (U : List α) (f h : α→Nat) (bill : α→List β) (x)
    (le : ∀ z∈U,f z≤h z) : issue U f bill x ≤ issue U h bill x :=
  DegreeLedger.sum_map_le _ _ _ (fun z hz => Nat.mul_le_mul_right _ (le z hz))

theorem issue_add (U : List α) (f h : α→Nat) (bill : α→List β) (x) :
    issue U f bill x + issue U h bill x = issue U (fun a => f a+h a) bill x := by
  simp only [issue,Nat.add_mul,Graph.sum_map_add]

end Tariff

namespace AtomDecomposition

variable {g K w N : Nat} {F : Family g} {L : Fin g→Nat} {D U : AtomDecomposition F K}

noncomputable def route (D : AtomDecomposition F K) (i) (p : List Hop)
    (f : Fin (F i).order→Nat) :=
  Tariff.issue (D i).anchors f ((D i).follow p)

noncomputable def fixedTest (D : AtomDecomposition F K) (i) (p : List Hop) :=
  D.route i p (D.sourceCost i)

theorem route_mass (B : U.Costed w N L) (i p f) :
    ((U i).anchors.map (U.route i p f)).sum ≤
      2^p.length*((U i).anchors.map f).sum :=
  Tariff.width _ (B.anchors i) _ _ ((U i).follow p)
    (fun _ m _ h => (U i).follow_retained _ (B.previous i) m p _ h)
    _ (fun z _ => (U i).follow_cost (B.short i) p z)

theorem fixed_mass (B : U.Costed w N L) (i p) :
    ((U i).anchors.map (U.fixedTest i p)).sum ≤
      2^p.length*(2*((F i).order+2*(F i).size)) :=
  Nat.le_trans (route_mass B i p _) (Nat.mul_le_mul_left _ (U.source_total B i))

theorem fixed_unfold (B : U.Costed w N L) (i p) :
    U.fixedTest i p =
      Tariff.issue (U.atGuest i) (U.allowance i)
        (fun a => (U.gates i a).flatMap ((U i).follow p)) :=
  (Tariff.transit _ (B.anchors i) _ _ (U.gates i) (fun _ _ _ m => (B.anchor m).1)
    ((U i).follow p)).symm

theorem fixed_here (B : U.Costed w N L) (i) : U.fixedTest i []=U.sourceCost i := by
  rw [fixed_unfold B]
  have e (a) : (U.gates i a).flatMap ((U i).follow [])=U.gates i a :=
    List.flatMap_singleton' _
  simp only [e]
  rfl

theorem fixed_zero (B : U.Costed w N L) (nh : U.NoHubPredecessor) (i p z)
    (off : z∉(U i).anchors ∨ z∈(U i).hubs) :
    U.fixedTest i p z=0 := by
  rw [fixed_unfold B]
  unfold Tariff.issue
  rw [List.map_congr_left (g:=fun _ => 0) (fun a _ => by
    have t : ((U.gates i a).flatMap ((U i).follow p)).countP (fun y => decide (y=z))=0 := by
      rw [List.countP_eq_length_filter]
      have e : ((U.gates i a).flatMap ((U i).follow p)).filter (fun y => decide (y=z))=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y m
        have eq := of_decide_eq_true (List.mem_filter.mp m).2
        subst y
        obtain ⟨q,g,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
        exact off.elim
          (fun r => r ((U i).follow_retained _ (B.previous i) (B.anchor g).1 p _ h))
          ((U i).follow_retained _ (nh i) (B.anchor g).2 p _ h)
      rw [e]; rfl
    rw [t,Nat.mul_zero]),DegreeLedger.sum_map_const,Nat.zero_mul]

namespace Expansion
variable (R : D.Expansion)

theorem due_walk (B : D.Costed w N L) (i u p f) :
    R.due i u p f = D.route i p (R.due i u [] f) := by
  have h : R.due i u [] f = Tariff.issue (D.atGuest i) f (R.port i u) := by
    simp only [due,funext (R.roster_here i u)]
  rw [h]
  exact Tariff.transit _ (B.anchors i) _ _ (R.port i u)
    (fun _ _ _ m => (B.anchor (R.port_subset _ _ _ m)).1) ((D i).follow p)

theorem both_ports (i f z) :
    R.due i .primary [] f z + R.due i .secondary [] f z =
      (((D.atGuest i).filter fun a => decide (z∈D.gates i a)).map f).sum := by
  rw [R.due_formula,R.due_formula,←Graph.sum_map_add,Tariff.filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases h : R.chosen i a z <;> simp [port,h]

end Expansion
end AtomDecomposition
end BHPT.AtomPrep
