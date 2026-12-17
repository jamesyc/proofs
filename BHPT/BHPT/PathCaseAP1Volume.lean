module
public import BHPT.PathCaseADegreeJoined

@[expose] public section

/-! Tie the P1 row stock normalization to the exact crop volume and
the genuine pin census. This is the same normalized stock already
used to choose the roster joint book. -/
namespace BHPT.AtomPrep.Parity.Volume
open BHPT.SmallCore PathCase PTilt Coins Nibble Decomp PinMerge TerminalMoments
variable {g n A : Nat} {F : Family g} {D : (i : Fin g)→BarePacking (F i)}
    {C : Plans D} (V : Volume C n)
    {H : List (HubPlacement (hostOrder n) g)} {δ M : Rat}

theorem fraction_unpinned (v0 : 0<hostOrder n) (n0 : 0<n)
    (total : V.unpinned+(H.map HubPlacement.pins).sum=hostBudget n) :
    fraction (n:=n) V.unpinned=(rosterLoadProfile H n v0).stock := by
  let Nv : Rat := hostOrder n
  let n' : Rat := n
  let t : Rat := (H.map HubPlacement.pins).sum
  let u : Rat := V.unpinned
  have m := congrArg (fun a : Nat => (a:Rat)) total
  rw [hostBudget,Rat.natCast_add,Rat.natCast_mul] at m
  change u+t=n'*Nv at m
  have m' := congrArg (fun a : Rat => a*(n'*Nv)⁻¹) m
  rw [Rat.add_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr n0) (Rat.natCast_pos.mpr v0))),Rat.inv_mul_rev] at m'
  change fraction (n:=n) V.unpinned=1-Nv⁻¹*(n'⁻¹*t)
  unfold fraction hostBudget
  simp only [Rat.div_def]
  rw [Rat.natCast_mul,Rat.inv_mul_rev]
  change u*(Nv⁻¹*n'⁻¹)=1-Nv⁻¹*(n'⁻¹*t)
  grind

theorem p1_stock_on_volume (v0 : 0<hostOrder n) (n0 : 0<n)
    (book : RosterJointBook H n A δ M (rosterLoadProfile H n v0))
    (total : V.unpinned+(H.map HubPlacement.pins).sum=hostBudget n)
    (δ0 : 0<δ) (δ1 : δ≤1) (M1 : 1≤M) (parents : ParentLaws C (hostOrder n))
    (y : Fin (hostOrder n)) (a : Rat) (a0 : 0≤a) :
    let J := book.cutLaw v0 δ0 δ1 M1 none
    let P := V.input J parents
    Box (idealPinDegree H book.pin.O y+offDegree (p1Joint (book.law none) P) y+
      ((hostOrder n-1:Nat):Rat)*(P.pathMass-2*a)-((hostOrder n-1:Nat):Rat))
      (2*a*((hostOrder n-1:Nat):Rat)+1) := by
  intro J P
  have stock := V.fraction_unpinned v0 n0 total
  have common := (book.cut_law_all v0 δ0 δ1 M1 none book.normal_all).2.2
  have spine : P.spine=book.pathSpine := by
    funext y z
    change symmJoint J y z=_
    unfold symmJoint RosterJointBook.pathSpine
    change J.joint=_ at common
    rw [common]
  exact p1_ideal_degree v0 book P spine ((V.mass_eq J parents).trans stock)
    rfl n0 (Rat.le_of_lt δ0) a a0 y

end BHPT.AtomPrep.Parity.Volume
