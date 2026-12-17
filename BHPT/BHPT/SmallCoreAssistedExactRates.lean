module
public import BHPT.SmallCoreAssistedCenterChoices

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Paper's 65% offered palette is more than enough for a point of
earlier degree at most 45% of Q, inclusive of the forbidden loop. -/
theorem single_probe_budget (E : List (Edge w)) (y : Fin w) (q floor : Nat)
    (big : 100≤q) (available : 65*q≤100*floor)
    (earlier : 100*(debitTargets E y).length≤45*q) :
    10*(incompat E (.single y)).length≤9*floor := by
  rw [targets_measured E (.single y)]
  have value : mass [y] (fun x => (debitTargets E x).length)=(debitTargets E y).length := by
    simp [mass]
  rw [show (Test.single y).heads=[y] from rfl,value]
  simp
  omega

/-- Future guard labels have never been centers, hence at most one paid
incident edge per earlier system. Their two exceptional sets can simply
be added; prior-neighbor disjointness is not used for this estimate. -/
theorem pair_probe_budget (E : List (Edge w)) (x y : Fin w) (q floor r : Nat)
    (big : 100≤q) (available : 65*q≤100*floor) (scale : 9*r≤q)
    (earlierX : (debitTargets E x).length≤r) (earlierY : (debitTargets E y).length≤r) :
    10*(incompat E (.pair x y)).length≤9*floor := by
  rw [targets_measured E (.pair x y)]
  have value : mass [x,y] (fun u => (debitTargets E u).length)=
      (debitTargets E x).length+(debitTargets E y).length := by simp [mass]
  rw [show (Test.pair x y).heads=[x,y] from rfl,value]
  simp
  omega

/-- Legal branching keeps Q-image occupancy separate from previously
selected donor labels. The paper's per-kind bans can be charged by
list lengths; overlapping bans reduce rather than increase losses. -/
theorem room_sixtyfive (q reserve occ loss : Nat)
    (big : 100≤q) (sum : 100*(reserve+occ+loss+1)≤34*q) :
    ((65*q+99)/100)+reserve+occ+loss+1≤q := by
  omega

end BHPT.SmallCore.Assisted
