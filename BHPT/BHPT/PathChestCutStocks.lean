module
public import BHPT.PathChestCutIncidence

@[expose] public section

/-! Exact physical stock equations on the active named banks. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

variable {L : SideLayout b}
  (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)

def degreeKey (a k : Bool) := if k then some a else none
def degreeMultiplier (k : Bool) : Rat := if k then 2 else 1

include live sl sr in
theorem named_edge_toll (a k : Bool) (e : Edge (hostOrder b)) (he : e∈G.edges) :
    ((List.finRange b).map fun i => markDegree E.side (FStock.named L a i) k e).sum =
      if bankTag E.side e=degreeKey a k then degreeMultiplier k else 0 := by
  obtain ⟨l,r⟩ := live.active e he
  unfold markDegree
  by_cases h : ((E.side e.low==E.side e.high)==k)=true
  · simp only [h,ite_true,rat_sum_map_add,active_marker sl sr a l,active_marker sl sr a r]
    cases u : E.side e.low <;> cases v : E.side e.high <;> cases a <;> cases k <;>
      simp [u,v,degreeMultiplier,bankTag,degreeKey] at h ⊢ <;> grind only
  · simp only [ite_eq_right h,rat_sum_const,Rat.mul_zero]
    cases u : E.side e.low <;> cases v : E.side e.high <;> cases a <;> cases k <;>
      simp [u,v,bankTag,degreeKey] at h ⊢

include live sl sr in
theorem named_degrees (a k : Bool) :
    ((List.finRange b).map fun i => (amount E.side (FStock.named L a i) k G:Rat)).sum =
      degreeMultiplier k*((bankEdges E (degreeKey a k)).length:Rat) := by
  simp only [degree_from_edges]
  rw [rat_sum_map_swap,Rat.mul_comm,←rat_sum_const,bankEdges,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [named_edge_toll E live sl sr a k e he,decide_eq_true_eq]

theorem bank_diagonal (s : Bool) :
    edgeDiag E.side G.edges s = ((bankEdges E (some s)).length:Int) := by
  unfold edgeDiag bankEdges
  induction G.edges with
  | nil => simp
  | cons e W ih =>
    cases h : E.side e.low <;> cases k : E.side e.high <;> cases s <;>
      simp [EFlip.diagonal,bankTag,h,k] at ih ⊢ <;> omega

theorem bank_partition :
    (bankEdges E (some false)).length+(bankEdges E (some true)).length+
      (bankEdges E none).length=G.edges.length := by
  unfold bankEdges
  induction G.edges with
  | nil => simp
  | cons e W ih =>
    cases h : bankTag E.side e with
    | none => simp [h]; omega
    | some v => cases v <;> simp [h] <;> omega

end BHPT.PathCase.StageG
