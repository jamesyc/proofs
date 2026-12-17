module
public import BHPT.PathProgramDegreeTicks
public import BHPT.PathProgramDegreeGeometry

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin PTilt

def pathDegreeL (c : Nat) (a : Rat) :=
  natCeil (256*(primaryMax c+primaryMin c/2)/a)+1

def pathDegreeCutoff (w K c : Nat) (a : Rat) :=
  max (Program.p1GeometryCutoff w K (2*prepCoeff w K) 10 (primaryMin c) (primaryMax c) a)
    (max (pathDegreeSparseCutoff (2*prepCoeff w K) 10 (pathSourceRatio c+primaryMax c) (a/800))
      (natCeil (16/a)))

theorem path_degree_cutoff (w K c : Nat) {a : Rat} {v : Nat}
    (a0 : 0<a) (large : pathDegreeCutoff w K c a≤v) :
    Program.p1GeometryCutoff w K (2*prepCoeff w K) 10 (primaryMin c) (primaryMax c) a≤v ∧
    pathDegreeSparseCutoff (2*prepCoeff w K) 10 (pathSourceRatio c+primaryMax c) (a/800)≤v ∧
    16≤a*(v:Rat) := by
  obtain ⟨geo,ex,raw⟩ := Nat.max_le.mp large |>.imp_right Nat.max_le.mp
  have a16 : 0≤16/a := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr a0))
  have b := Rat.le_trans (natCeil_between _ a16).1 (Rat.natCast_le_natCast.mpr raw)
  have h := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt a0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a0),Rat.mul_comm (v:Rat)] at h
  exact ⟨geo,ex,h⟩

end BHPT.AtomPrep.Parity
