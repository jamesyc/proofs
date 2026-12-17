module
public import BHPT.PathChestRemaining

@[expose] public section

/-! A closed bound for taking a simultaneous integral partial
cover. The external clauses below concern only the syntax and
number of requested measurements. All global matching premises
are derived from the fractional panel. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear Vacancy
variable {b k t R D K : Nat} {v : Data b} {U : Pages b} {W : Volume b}
  {IO OI : Sheets b} {η : Rat} {ι : Type}

def roundCut (k D K : Nat) (η : Rat) :=
  max 65536 (matchingCutoff 3 D K 1 4 2 (congestion k) η)

structure Roster (B : Book b) (L : List ι) (D K : Nat)
    (T : ι → ProductTest B.resources B.bids) (Y : ι → List (Fin B.resources)) where
  checks : FractionalTests B.net B.price 3 D 1 ι L T Y
  length : ∀ j ∈ L, ((T j).length:Rat) ≤ 2*mass B.M ∧ ((Y j).length:Rat) ≤ 4*mass B.M
  rows : (fractionRows B.net B.price L T).length + 2*L.length ≤ B.M.length^K

theorem partial_at_cutoff (s : Split v) (a : Panel v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (big : precision k R ≤ t) (pos : 0 < η)
    (size : roundCut k D K η ≤ (v.I ++ v.O).length)
    (L : List ι) (T : ι → ProductTest (sheet s a.density).resources (sheet s a.density).bids)
    (Y : ι → List (Fin (sheet s a.density).resources))
    (q : Roster (sheet s a.density) L D K T Y) :
    ∃ S : State (sheet s a.density).net, S.matching.Nodup ∧
      Partial v (Book.chosen (B:=sheet s a.density) S) ∧
      ∀ j ∈ L, Box (actualTest S (T j)-referenceTest (T j)) (η*mass (v.I ++ v.O)) := by
  let B := sheet s a.density
  have sizes := Nat.max_le.mp size
  obtain ⟨S,h,u⟩ := fractional_matching_at_cutoff 3 D K (by decide) 1 4 2
    (congestion k) η (by decide) (by decide) (by decide) (congestion_pos k) pos
    (v.I ++ v.O).length sizes.2 B.net B.price L T Y B.rank q.checks
    (fun i => Rat.le_of_lt (B.price_pos i)) (panel_rows s a)
    (panel_pair s a big sizes.1) q.length q.rows
  exact ⟨S,h,leftover s a.density val simple bal S,u⟩

end BHPT.PathCase.Engine.Round
