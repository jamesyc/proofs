module
public import BHPT.AtomDecompALorder

@[expose] public section

/-! A marked native rooted template. Marked ordinary vertices
are leaves of the ordered arborescence and no attached root may
be marked. The zero marking recovers the literal unmarked steps. -/
namespace BHPT.AtomPrep
open Coins Binary Nibble BulkPattern
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S}

structure SpurChain (R : RootedBulk S) where
  marked : Spur.Flags
  outside : ∀ i,S.free≤i→marked i=false
  parents : ∀ i,i+1<S.free→marked (R.parent i)=false
  primary : 0<S.fixed→∀ i,i+1=S.free→marked i=false

namespace SpurChain
variable (U : SpurChain R) (B : TrialBounds E p)

def plain (R : RootedBulk S) : SpurChain R where
  marked _ := false
  outside _ _ := rfl
  parents _ _ := rfl
  primary _ _ _ := rfl

theorem leaves_trunk : Spur.Leaves U.marked R.stem S.free := by
  intro i _
  unfold RootedBulk.stem
  split
  next l => exact U.parents i l
  exact U.outside _ (Nat.le_refl _)

theorem leaves_bare : Spur.Leaves U.marked R.parent (S.free-1) :=
  fun i h => U.parents i (by omega)

theorem safe (u : Fin v) : Spur.Safe U.marked (R.atAnchor B u) := by
  unfold RootedBulk.atAnchor
  split
  · exact Spur.conditional_clean B true R.stemOrder U.leaves_trunk u
  exact Spur.whole_clean B true R.bareOrder U.leaves_bare

def atAnchor (u : Fin v) := Spur.changeSteps B.order_pos U.marked (R.atAnchor B u)

def actualSteps := U.atAnchor B (R.start B.order_pos)

theorem atAnchor_size (positive : 0<S.free) (u : Fin v) :
    (U.atAnchor B u).length=S.free :=
  (Spur.change_size B.order_pos _ _).trans (R.atAnchor_size B positive u)

theorem actual_length (positive : 0<S.free) :
    (U.actualSteps B).length=S.free :=
  U.atAnchor_size B positive _

theorem plain_at (R : RootedBulk S) (u : Fin v) :
    (plain R).atAnchor B u=R.atAnchor B u :=
  Spur.change_none B.order_pos _

theorem erased (X : BulkPattern v) (l : X.length=S.free)
    (pos : 0<S.free) (u : Fin v) :
    (v:Rat)^(pins X).length*price (U.atAnchor B u) X =
      (v:Rat)^(pins (Spur.erase U.marked X)).length *
        price (R.atAnchor B u) (Spur.erase U.marked X) :=
  Spur.erased_price B.order_pos (U.safe B u) (l.trans (R.atAnchor_size B pos u).symm)

end SpurChain
end BHPT.AtomPrep
