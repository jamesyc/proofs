module
public import BHPT.PathProgramUnifiedPaid
public import BHPT.PathProgramUnifiedRejoin
public import BHPT.AtomDecompNormalize

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathUnifiedSetup
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening Binary RawThin BulkSnapshot ParityOrientation
variable {c h n g : Nat} {U : Orders c (pathSeed c) h} {goal : Rat} (X : PathUnifiedSetup U goal)
    {F : Family g} {P : (i : Fin g)→BarePacking (F i)} (s : NormalStock n F)
    (stock : hostBudget n≤162*c*bareStock F P) (fine : pathTiltSeed c≤h)
    (Y : X.Ready n)
variable (D : X.Draw s stock fine Y)

include X s stock fine Y D in
set_option maxHeartbeats 13000000 in
theorem finish_from_draw (gcap : goal≤pathPostGoal U) (big : pathLiteralCOrder U≤n) :
    Nonempty (Packing n F) := by
  obtain ⟨V,scatter⟩ := X.payment s stock fine Y D
  obtain ⟨Z,I,market,⟨r,rs,adj,cols⟩,away⟩ := X.paid s stock fine Y D V
  exact X.finish_true_B s stock fine Y D V gcap big scatter Z I market rs adj cols away

include X s stock fine Y in
set_option maxHeartbeats 4500000 in
theorem finish (gcap : goal≤pathPostGoal U) (big : pathLiteralCOrder U≤n) :
    Nonempty (Packing n F) := by
  obtain ⟨D⟩ := X.draw s stock fine Y
  exact X.finish_from_draw s stock fine Y D gcap big

end BHPT.AtomPrep.Parity.PathUnifiedSetup

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PathOpening
variable {c h : Nat}

/-- The bare-path branch, including restoration of parity leaves on the
original guests and one uniform finite cutoff. -/
theorem normal_bare_path_eventual (U : Orders c (pathSeed c) h)
    (c0 : 0<c) (fine : pathTiltSeed c≤h) :
    ∃ cutoff : Nat,∀ {n g : Nat} {F : Family g} (P : (i : Fin g)→BarePacking (F i)),
      cutoff≤n → NormalStock n F → hostBudget n≤162*c*bareStock F P → Nonempty (Packing n F) := by
  obtain ⟨X⟩ := path_unified_setup U c0 (pathPostGoal_pos U)
  refine ⟨max X.cutoff (pathLiteralCOrder U),?_⟩
  intro n g F P big s count
  have e := Nat.max_le.mp big
  exact X.finish s count fine (X.ready e.1) Rat.le_refl e.2

theorem normal_path_eventual (c : Nat) (c0 : 0<c) :
    ∃ np,∀ n,np≤n→NormalPathBranch c n := by
  let U := standardOrders c (pathSeed c) (pathTiltSeed c)
  obtain ⟨np,build⟩ := normal_bare_path_eventual U c0 (Nat.le_refl (pathTiltSeed c))
  refine ⟨np,?_⟩
  intro n h
  intro g F P norm room
  exact build P h norm room

end BHPT.AtomPrep.Parity
