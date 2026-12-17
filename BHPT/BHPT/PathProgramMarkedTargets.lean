module
public import BHPT.PathProgramPalette
public import BHPT.PathCaseAMarkedEnvelope
public import BHPT.PathCaseAOriginalMark

@[expose] public section

/-! Before the first draw the *same* sorted free rank is priced as
uniform iff it is an original marked spur.  Later board construction
cannot change that choice. -/
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary
variable {g n c d h v w K k l : Nat}


namespace PathOpening
variable {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (cut : pathFillCutoff w K c≤hostOrder n)
    (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)
    (fine : pathTiltSeed c≤h) (prices : PathPrices U n a ζ G)


noncomputable def mark :=
  A.S.pathPreMark A.C A.high A.ok A.R

noncomputable def markedTargets (area : pathAreaCutoff c≤hostOrder n) (B : A.X.PathSourceBank A.J G) :
    PColorTargets B.bank G :=
  let d := (primary_floor_ranges c0).2.2.2.2
  B.path_marked_targets_from_trim_with_envelope (Nat.succ_pos _) (A.S.trim A.C A.high A.ok) A.R
    (A.working c0 cut s stock fine) A.mark rfl s.positive (A.guest_sizes s) d.1 d.2.1
    (by rw [prices.delta];exact Rat.le_refl)
    (prepKappa c) (by have := d.1;unfold prepKappa;simp only [Rat.div_def];grind only)
    (by have := d.1;unfold prepKappa;simp only [Rat.div_def];grind only)
    (A.working_caps c0 cut s stock fine)
    (by rw [prices.kappa]; exact path_area_paid c0 area)


variable (area : pathAreaCutoff c≤hostOrder n) (B : A.X.PathSourceBank A.J G)
local notation "T" => (A.markedTargets c0 cut s stock fine prices area B)
theorem marked_physical : (T).remainder=A.J.residual := rfl

theorem marked_seats (D : BulkBoard A.R (hostOrder n) 5)
    (clean : A.R.clean (A.S.flagged A.C A.high A.ok)) :
    (T).ordinary=(A.working c0 cut s stock fine).pathIdealDensity
      (fun a=>(A.S.pathChanges A.C A.high A.ok clean D a).marked) := by
  have h : (fun a=>(A.S.pathChanges A.C A.high A.ok clean D a).marked)=A.mark := by
    funext a x
    exact A.S.path_mark_before_board A.C A.high A.ok A.R D clean a x
  rw [h]
  rfl
end PathOpening
end BHPT.AtomPrep.Parity
