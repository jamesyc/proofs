module
public import BHPT.PathCLaunchAnchors

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine BHPT.Binary
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

/-- One physical endpoint pair may be repeated across guests. The
original multiplicity budget counts every such occurrence, and deleting
paid paths cannot increase it. -/
def pairTest (x y : V) (p : V×V) : Bool :=
  ((x==p.1) || (x==p.2)) && ((y==p.1) || (y==p.2))

theorem launch_scattered (U : LaunchDeck L S j q g n t) {r : Nat}
    (cap : ∀ x y,x≠y → ((allSevenPairs I).countP (pairTest x y))≤r) :
    scatteredEnds U.seven r := by
  intro x y ne
  have eq := (whole_seven_partition U).countP_eq (p:=pairTest x y)
  rw [List.countP_append] at eq
  have h := cap x y ne
  change count (List.finRange t) (fun a=>atEnd U.seven a x && atEnd U.seven a y)≤r
  have same : (rosterPairs U.seven.roster).countP (pairTest x y) =
      count (List.finRange t) (fun a=>atEnd U.seven a x && atEnd U.seven a y) := by
    unfold rosterPairs pairTest count
    rw [List.countP_map, ←List.countP_eq_length_filter]
    rfl
  omega

end BHPT.PathCase.StageG.CPanel
