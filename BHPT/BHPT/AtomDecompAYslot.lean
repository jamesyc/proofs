module
public import BHPT.AtomDecompAYdir

@[expose] public section

/-! The slot observable varies with the measured parent image
and is zero at all sites outside the specified guest. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v}

def lane (i : Fin g) (f : D.LeafID→Fin v→Rat) (b : Fin v→Rat)
    (u : D.LeafID) (y : Fin v) :=
  if D.treeOf u=i then b y*f u y else 0

theorem lane_other (i : Fin g) (f : D.LeafID→Fin v→Rat) (b : Fin v→Rat)
    (u : D.LeafID) (y : Fin v) (h : D.treeOf u≠i) :
    lane (D:=D) i f b u y=0 := ite_eq_right h

open scoped Classical in
noncomputable def adjacent (G : Graph v) (z y : Fin v) : Rat :=
  if G.Adj z y then 1 else 0

theorem lane_box (i : Fin g) (f : D.LeafID→Fin v→Rat)
    (G : Graph v) (z : Fin v) (bound : ∀ u y,Box (f u y) 1)
    (u : D.LeafID) (y : Fin v) :
    Box (lane (D:=D) i f (adjacent G z) u y) 1 := by
  unfold lane adjacent
  split
  · split
    · rw [Rat.one_mul];exact bound _ _
    · rw [Rat.zero_mul];unfold Box;decide
  · unfold Box;decide

theorem lane_identity (P : TerminalRoster D.idList.length v g)
    (same : P.guest=D.treeOf) (i : Fin g) (G : Graph v) (z : Fin v)
    (F : FrozenTerminalCoefficients D.idList.length v) :
    Routing.tally (D:=D) (lane (D:=D) i (fun u y => F.weight u y z) (adjacent G z)) P=
      F.slotObs P G i z := by
  classical
  rw [Routing.tally,FrozenTerminalCoefficients.slotObs,TerminalRoster.slotIndex,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  by_cases e : D.treeOf u=i
  · by_cases q : G.Adj z (P.image u) <;> simp [lane,adjacent,same,e,q]
  · simp [lane,same,e]

namespace TipBook
variable (J : TipBook R A n)

theorem lane_goal (i : Fin g) (f : D.LeafID→Fin v→Rat) (b : Fin v→Rat) :
    J.goal (lane (D:=D) i f b)=
      (((List.finRange D.idList.length).filter (fun u => decide (D.treeOf u=i))).map
        fun u => ((List.finRange v).map fun y =>
          (J.plan.law u).first y*b y*f u y/(v:Rat)).sum).sum := by
  rw [goal,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  by_cases h : D.treeOf u=i
  · simp only [testMean,lane,decide_eq_true_eq,ite_eq_left h,Rat.mul_assoc]
  · simp [testMean,lane,h,rat_sum_const,Rat.div_def]

theorem ideal_slot {B : NativeBank v g} {C : SColorScale} (T : Tape J B C)
    (far : Directed v→Bool) (M : Rat) (i : Fin g) (z : Fin v) :
    let L := J.plan.pre T.colors far
    J.goal (lane (D:=D) i (fun u y => (L.coeffs M).weight u y z)
      (fun y => L.physical (y,z)))=L.slotIdeal M i z :=
  J.lane_goal _ _ _

end TipBook
end BHPT.AtomPrep.AtomDecomposition
