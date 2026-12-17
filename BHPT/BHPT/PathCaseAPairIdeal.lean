module
public import BHPT.PathCaseAPairScalar
public import BHPT.TerminalPhysicalInterior

@[expose] public section

/-! The deck's two-slot ideal is frozen over original job ranks.
A marked child's corrected two-orientation mean is its parent's
two location marginals, not the unaltered joint law. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion}

namespace SeatPlan
variable (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)

noncomputable def pathPairKernel (a : Fin D.jobs.length) (x y : Fin v) (low high : Nat) :=
  if mark a low then
    if h : high<(BulkSeed.emptyRow (R:=R) (S.witness a) a).free then
      (S.profile a ⟨high,h⟩).first x+(S.profile a ⟨high,h⟩).first y
    else 0
  else BulkBoard.joint (S.law a) x y

noncomputable def pathPairInterior (i : Fin g) (x y : Fin v) :=
  ((D.atGuest i).map fun a=>((BulkSeed.emptyRow (R:=R) (S.witness a) a).inside.map
    (fun t=>S.pathPairKernel mark a x y t.low.val t.high.val)).sum).sum

theorem path_pair_kernel_nonneg (a : Fin D.jobs.length) (x y : Fin v)
    (low high : Nat) :
    0≤S.pathPairKernel mark a x y low high := by
  unfold pathPairKernel
  split
  · split
    · exact Rat.add_nonneg (Rat.le_of_lt ((S.profile a _).first_pos x))
        (Rat.le_of_lt ((S.profile a _).first_pos y))
    · exact Rat.le_refl
  · exact Rat.add_nonneg ((S.law a).joint_nonneg _) ((S.law a).joint_nonneg _)

theorem path_pair_interior_nonneg (i : Fin g) (x y : Fin v) :
    0≤S.pathPairInterior mark i x y := by
  unfold pathPairInterior
  exact sum_nonneg _ _ (fun a _=>sum_nonneg _ _ (fun t _=>S.path_pair_kernel_nonneg mark a x y t.low.val t.high.val))

end SeatPlan

namespace BulkBoard
variable (B : BulkBoard R v c) (M : B.Changes)

theorem path_ideal_two_words (a : Fin D.jobs.length) (t : LocalEdge (B.job a))
    (live : t∈(B.job a).graph.edges) (inside : t.high.val<(B.job a).free)
    (x y : Fin v) :
    let L := B.cell a
    (M a).unitAverage L.trials (double (B.job a).free t.low.val t.high.val x y)+
      (M a).unitAverage L.trials (double (B.job a).free t.low.val t.high.val y x)=
    B.readSeat.pathPairKernel (fun a j=>(M a).marked j) a x y t.low.val t.high.val := by
  intro L
  obtain ⟨b,eq⟩ := (M a).unitAverage_pair L.trials t live inside
  rw [eq,eq]
  simp only [SeatPlan.pathPairKernel]
  change (if (M a).marked t.low.val then _ else _)+(if (M a).marked t.low.val then _ else _)=_
  by_cases marked : (M a).marked t.low.val=true
  · simp only [marked,ite_true]
    have inside' : t.high.val<(BulkSeed.emptyRow (R:=R) (B.readSeat.witness a) a).free := inside
    rw [dite_eq_left inside']
    have loc (z : Fin v) :
        (L.source.orient (L.root.polarity L.trials t.high.val)).first z =
          (B.readSeat.profile a ⟨t.high.val,inside⟩).first z := by
      unfold SeatPlan.profile SeatPlan.side L
      dsimp only [readSeat]
      rw [B.shape a]
      rfl
    rw [loc x,loc y,Rat.add_comm]
  · simp only [marked]
    change (L.source.orient b).joint (y,x)+(L.source.orient b).joint (x,y)=
      L.source.joint (x,y)+L.source.joint (y,x)
    cases b
    · rfl
    · exact Rat.add_comm _ _

end BulkBoard
end BHPT.AtomPrep.PinMerge
