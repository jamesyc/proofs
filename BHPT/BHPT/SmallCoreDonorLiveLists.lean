module
public import BHPT.SmallCoreDonorTerminalRates

@[expose] public section

namespace BHPT.SmallCore
open Assisted

def liveHeads (E : List (Edge v)) (R : List (Fin v)) (x : Fin v) : List (Fin v) :=
  Hall.without R (targetsInto E R x)

theorem live_heads_length (E : List (Edge v)) (R : List (Fin v)) (x : Fin v)
    (nd : E.Nodup) (rn : R.Nodup) :
    (liveHeads E R x).length+(targetsInto E R x).length=R.length := by
  rw [Nat.add_comm]
  apply Hall.length_without rn ((debit_targets_nodup nd x).filter _)
  intro a am
  exact of_decide_eq_true (List.mem_filter.mp am).2

theorem live_heads_adj (E : List (Edge v)) (R : List (Fin v)) {x y : Fin v}
    (ne : x≠y) (hit : y∈liveHeads E R x) :
    (debitForest (Edge.graphComplete v) E).Adj x y := by
  let e := Edge.ofDistinct x y ne
  have check := Hall.mem_without.mp hit
  have fresh : e∉E := by
    intro paid
    apply check.2
    refine List.mem_filter.mpr ⟨?_,decide_eq_true check.1⟩
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨paid,decide_eq_true (ofDistinct_incident ne)⟩,
      other_ofDistinct ne⟩
  refine ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete _,fresh⟩,?_⟩
  unfold e Edge.ofDistinct
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

namespace Regular.Panel
open SafePairs MultiLeaf BlockEligibility SampleFactorial.Tickets
variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

noncomputable def liveAllowed (E : List (Edge v)) (R : List (Fin v))
    (e : Fin A.remainder.length) : List (Fin v) := liveHeads E R (A.globalResidual.right e)

/-- Instantiate the terminal donor lists in the actual old graph.
The only budget is the real forbidden incidence per donor host;
the reserve previously spent within S removes no additional
candidate in R. -/
theorem pay_from_measured_crossings (E : List (Edge v)) (nd : E.Nodup)
    (S R : List (Fin v)) (rn : R.Nodup) (apart : ∀ x∈R,x∉S)
    (home : ∀ a,A.loc.toFun a∈S) (headPanel : A.heads⊆S)
    (k : Nat) (fits : exactMean F+δ*exactMean F≤(k:Rat))
    (rate : ∀ a,k+(targetsInto E R (A.loc.toFun a)).length≤R.length) :
    ∃ C : A.globalResidual.LeafBill (debitForest (Edge.graphComplete v) E) (A.liveAllowed E R),
      ∃ T : A.TerminalHeads,T.target=C.head ∧
        (∀ e∈C.spent,e∉E ∧ (e.low∈S ∨ e.high∈S)) ∧
        (A.terminalRows T).map (receiptName A.globalFrames)=C.spent.map Subtype.val := by
  have g := A.physical_upper k fits
  apply A.pay_donor_terminal E S home headPanel _ k g.1 g.2
    (fun _ => Hall.without_nodup rn)
  · intro e
    have budget := rate ((residualGraph B.core.frames A.ledger).right e)
    have count := live_heads_length E R (A.globalResidual.right e) nd rn
    change k≤(liveHeads E R (A.globalResidual.right e)).length
    change k+(targetsInto E R (A.globalResidual.right e)).length≤R.length at budget
    omega
  · intro e y h
    have outside := apart y (Hall.mem_without.mp h).1
    refine ⟨live_heads_adj E R (fun eq => outside (eq ▸ home _)) h,outside⟩

end Regular.Panel
end BHPT.SmallCore
