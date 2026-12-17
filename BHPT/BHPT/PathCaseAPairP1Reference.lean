module
public import BHPT.PathCaseAPairP1

@[expose] public section

namespace BHPT.AtomPrep.Parity.Volume
open Decomp PathCase PTilt Coins Nibble PinMerge PinColor
variable {g n A : Nat} {F : Family g}
    {P : (i : Fin g)→BarePacking (F i)} {C : Plans P} (U : Volume C n)
    {H : List (HubPlacement (hostOrder n) g)} {δ M : Rat}
local notation "v0" => Nat.succ_pos (2*n)

theorem path_pair_reference (L : RosterJointBook H n A δ M (rosterLoadProfile H n v0))
    (d0 : 0<δ) (d1 : δ≤1) (m1 : 1≤M) (parents : ParentLaws C (hostOrder n))
    (mass : fraction (n:=n) U.unpinned=(rosterLoadProfile H n v0).stock)
    (x y : Fin (hostOrder n)) (q : Rat) (debit : q≤fraction (n:=n) (Parity.debit C)) :
    p1Joint (L.law none) (U.input (L.cutLaw v0 d0 d1 m1 none) parents) x y≤L.residual x y-q := by
  let J := L.cutLaw v0 d0 d1 m1 none
  let I := U.input J parents
  have common := (L.cut_law_all v0 d0 d1 m1 none L.normal_all).2.2
  have spine : I.spine=L.pathSpine := by
    funext x y
    change symmJoint J x y=_
    unfold symmJoint RosterJointBook.pathSpine
    change J.joint=_ at common
    rw [common]
  have eq : p1Joint (L.law none) I x y=L.residual x y-I.pathMass :=
    (L.law none).path_physical_exact I (rosterLoadProfile H n v0).stock L.residual
      (fun x y=>congrFun (congrFun spine.symm x) y) ((U.mass_eq J parents).trans mass)
      (fun x y=>by rw [L.path_spine_residual,spine]) x y
  change p1Joint (L.law none) I x y≤_
  rw [eq]
  change q≤I.pathMass at debit
  grind

end BHPT.AtomPrep.Parity.Volume
