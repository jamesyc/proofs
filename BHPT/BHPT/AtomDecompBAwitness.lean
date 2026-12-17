module
public import BHPT.AtomDecompBAdamage

@[expose] public section

/-! First witness row, including the diagonal case. Only a lower
bound on preservation of a common protected slot is used. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    {a p b e δ : Rat}


def jTask (D : AtomDecomposition F K) (H : Fin g×Fin v→Bool) (y z : Fin v) :=
  column (D:=D) y (fun _ => 1) (permitted H z)

def jMean (D : AtomDecomposition F K) (p : Rat) (y : Fin v) :=
  column (D:=D) y (fun _ => 1) (fun _ => p)

theorem jCap (H : Fin g×Fin v→Bool) (y z : Fin v) (u x) :
    Box (jTask D H y z u x) 1 :=
  column_box y z _ H (fun _ => by unfold Box;decide) u x

namespace Tape
include T in
theorem mean_floor (p0 : 0≤p) (y : Fin v) :
    C.leaf*J.b*p/3*(v:Rat)≤J.goal (jMean D p y) := by
  have v0 := Rat.natCast_pos.mpr J.v0
  have b0 := Rat.le_of_lt J.b0
  have l0 : 0≤C.leaf := by have := C.term0;have := C.ε0;grind
  have vb : (v:Rat)≤3*(n:Rat) := by
    have q := Rat.natCast_le_natCast.mpr (show v≤3*n by have := J.n0;have := J.order;omega)
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using q
  have a := Rat.mul_le_mul_of_nonneg_left vb
    (Rat.mul_nonneg (Rat.mul_nonneg l0 b0) p0)
  have bound := Rat.mul_le_mul_of_nonneg_right a
    (Rat.le_of_lt (Rat.inv_pos.mpr (show (0:Rat)<3 by decide)))
  rw [jMean,J.column_goal]
  refine Rat.le_trans ?_ (rat_sum_map_le _ (fun _ => J.b*p/(v:Rat)) _ ?_)
  · rw [rat_sum_const,List.length_finRange,T.amount]
    have t := Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)
    have r := Rat.mul_inv_cancel (3:Rat) (by decide)
    simp only [Rat.div_def]
    grind
  · intro u _
    rw [Rat.mul_one]
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right ((J.valid.profile u).left y).1 p0)
      (Rat.le_of_lt (Rat.inv_pos.mpr v0))

include T in
theorem paid_witness (p0 : 0≤p)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    {M allow : Fin g×Fin v→Bool} (t : EdgeTag v)
    (damage : ∀ i,t.arc.2∉A.occupied i→M (i,t.arc.2)=true→allow (i,t.arc.2)=true)
    (main : J.TwoReads I O W (jTask D M t.arc.1 t.arc.2) (jMean D p t.arc.1) e)
    (space : δ*(v:Rat)+(A.columnCap:Rat)+2*e*(v:Rat)≤C.leaf*J.b*p/3*(v:Rat)) :
    δ*(v:Rat)≤((guestsAt (Leaf.requests (I.layout.frame (R.pay W))) allow t).length:Rat) := by
  have h := (main.combine agree).1
  rw [jTask,column_is_J (D:=D) _ rfl] at h
  rw [←I.queue (R.pay W)]
  have k := positive_guest_transfer (I.ledger (R.pay W)) t allow M (A.occupiedBy t.arc.2)
    (fun i hi => damage i (fun m =>
      hi (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true m⟩)))
  have c := Rat.natCast_le_natCast.mpr (A.occupied_at t.arc.2)
  have f := T.mean_floor p0 t.arc.1
  grind

end Tape
end BHPT.AtomPrep.AtomDecomposition.TipBook
