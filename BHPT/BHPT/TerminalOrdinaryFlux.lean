module
public import BHPT.TerminalOrdinaryPressure

@[expose] public section

/-! The two ideal marginal charges of an actual interior edge, or a
primary contact and its free end, have the same sum. This is proved
from the construction, not assumed from the forecast. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern
variable {v g n : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
  {b : Bool} {π : Nat→Nat}

theorem BulkChain.alternates (B : TrialBounds E p) (b : Bool) (n : Nat)
    (π : Nat→Nat) (up : GoesUp π n) (i : Nat) (lt : i<n) :
    (create B b n π up).sense i = ! (create B b n π up).sense (π i) := by
  induction n generalizing π i with
  | zero => omega
  | succ n ih =>
    let ρ := fun k => π (k+1)-1
    have u : GoesUp ρ n := by
      intro k h
      have z := up (k+1) (by omega)
      unfold ρ;omega
    let P := create B b n ρ u
    have len : P.tree.side.length=n+1 := P.side_size
    have h := up i lt
    cases i with
    | zero =>
      have j : π 0-1<P.tree.side.length := by omega
      change (!P.tree.side[π 0-1]) = ! (( (!P.tree.side[π 0-1])::P.tree.side)[π 0]?).getD false
      rw [show ( (!P.tree.side[π 0-1])::P.tree.side)[π 0]?=P.tree.side[π 0-1]? from by
            conv => lhs; arg 2; rw [show π 0=π 0-1+1 by omega]
            rfl,List.getElem?_eq_getElem j]
      rfl
    | succ i =>
      rw [show π (i+1)=ρ i+1 by unfold ρ;omega]
      exact ih ρ u i (by omega)

namespace RootedBulk
variable (R : RootedBulk S) (B : TrialBounds E p)

theorem inside_alternates (t : LocalEdge S) (m : t∈S.graph.edges) (h : t.high.val<S.free) :
    R.polarity B t.low.val = ! R.polarity B t.high.val := by
  obtain ⟨l,a⟩ := R.inside_index m h
  unfold polarity
  by_cases j : 0<S.fixed
  · simp only [ite_eq_left j,←a]
    exact BulkChain.alternates B true _ _ R.stemOrder _ (by omega)
  simp only [ite_eq_right j,R.internal t m h]
  exact BulkChain.alternates B true _ _ R.bareOrder _ (by omega)

theorem first_alternates (t : LocalEdge S) (m : t∈S.graph.edges)
    (h : t.high.val=S.free+R.primary) (a : 0<S.fixed) :
    R.polarity B t.low.val = false := by
  have l := R.root t m h
  have e := BulkChain.alternates B true _ _ R.stemOrder t.low.val (by omega)
  have s : R.stem t.low.val=S.free := by rw [stem,ite_eq_right (by omega)]
  rw [polarity,ite_eq_left a,trunk,e,s,BulkChain.sense,BulkChain.root]
  rfl

theorem marginal_flux (E : EdgeLaw v) (y : Fin v) (q : Fin v→Rat)
    (sym : ∀z,E.joint (y,z)+E.joint (z,y)=2*q z) (b : Bool) :
    (v:Rat)*((E.orient (!b)).first y + (E.orient b).first y)=2*anchorSum q := by
  have h := List.map_congr_left (l:=List.finRange v) (fun z _ => sym z)
  have e := congrArg List.sum h
  rw [rat_sum_map_add,rat_sum_map_scale,E.row_sum,E.col_sum,←Rat.mul_add] at e
  cases b
  · exact e
  · change (v:Rat)*(E.second y+E.first y)=_
    rw [Rat.add_comm]
    exact e

end RootedBulk
end BHPT.AtomPrep
