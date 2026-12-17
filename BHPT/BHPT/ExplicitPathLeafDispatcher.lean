module
public import BHPT.PathConcreteUnifiedSetup
public import BHPT.NormalLeafTheorem
public import BHPT.PathProgramUnifiedFinish

@[expose] public section

namespace BHPT
open AtomPrep.Parity AtomPrep.Parity.PathOpening PathCase.StageG

/-- Deterministic coarse rates, set by the common density only. -/
abbrev dispatcherPathOrders (c : Nat) :=
  standardOrders c (pathSeed c) (pathTiltSeed c)

abbrev DispatcherPathSetup (c : Nat) :=
  PathUnifiedSetup (dispatcherPathOrders c) (pathPostGoal (dispatcherPathOrders c))

/-- The fixed pre-host arithmetic schedule. It does not extract any
witness from the packing theorem or select a favorable host. -/
def dispatcherPathSetup (c : Nat) (c0 : 0<c) : DispatcherPathSetup c :=
  canonicalPathSetup (dispatcherPathOrders c) c0 (pathPostGoal_pos (dispatcherPathOrders c))

def explicitPathCutoff {c : Nat} (X : DispatcherPathSetup c) : Nat :=
  max X.cutoff (pathLiteralCOrder (dispatcherPathOrders c))

theorem path_at_explicit_cutoff {c : Nat} (X : DispatcherPathSetup c) :
    ∀ n,explicitPathCutoff X≤n→NormalPathBranch c n := by
  intro n h _ F P normal stock
  have both := Nat.max_le.mp h
  exact X.finish normal stock (Nat.le_refl (pathTiltSeed c)) (X.ready both.1) Rat.le_refl both.2

/-- The maximum of the normalization, core, leaf-parent, and bare-path
requirements in guest-edge units. No final existential is inspected. -/
def explicitBHPTCutoffFor {c : Nat} (c0 : 0<c) (nc : Nat)
    (X : DispatcherPathSetup c) : Nat :=
  normalizedCutoff nc (normalLeafCutoff c c0) (explicitPathCutoff X)

theorem bhpt_at_explicit_cutoff_for {c : Nat} (c0 : 0<c) (nc : Nat)
    (X : DispatcherPathSetup c) (core : ∀ n,nc≤n→NormalCoreBranch c n) :
    ∀ n,explicitBHPTCutoffFor c0 nc X≤n→BHPTAt n :=
  normal_join_with_leaf c nc (explicitPathCutoff X) c0 core (path_at_explicit_cutoff X)

end BHPT
