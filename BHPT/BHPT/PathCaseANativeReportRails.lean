module
public import BHPT.PathCaseAOriginalRunRails
public import BHPT.PathCaseAOrigDrift

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage Coins Nibble FamilyAnchorState PinMerge AtomDecomposition
variable {v g K w l c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {D : AtomDecomposition W.family K}
    {R : D.Expansion} (B : BulkBoard R v c) (X : S.D.Scaffold v)

/-- Uniform original reach/crowding geometry, reused by all signed
native reports. The two forced old sites are paid by pathRailWidth. -/
def path_native_report_rails (w0 : 0<w) (l0 : 0<l) (few : g≤2*v)
    (roster : B.bank.roster=X.hub) (r pair cap bonus D₀ : Nat)
    (rad : 2*r≤B.reach) (pair0 : 0<pair) (cap0 : 0<cap)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (i : Fin g) :
    B.OriginalRails S.D r pair cap bonus (pathRailWidth v w K l B.reach D₀ pair cap bonus) i where
  meeting := S.meetings
  radius := rad
  pair0 := pair0
  cap0 := cap0
  degree := D₀
  bounded := fun x=>roster.symm ▸ degree x
  pairB := railPairs pair cap bonus
  hostB := railHosts v w l cap
  pairs := path_run_pair_rooms pair cap bonus pair0
  hosts := S.path_run_hosts w0 l0 few cap cap0
  size := S.path_run_rail_width w0 l0 B.reach D₀ pair cap bonus i

end BHPT.AtomPrep.Parity.Program
