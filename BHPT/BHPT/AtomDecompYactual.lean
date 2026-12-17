module
public import BHPT.AtomDecompYlens

@[expose] public section

/-! The posted comparison evaluates the actual oriented job ledger.
In particular a predecessor may be reached through multiple roles:
it is then charged exactly that many times. The template data used
to index the tests stay frozen; evaluation changes the observed
host, not the coefficient family after seeing the tape. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Nibble Coins PinMerge
variable {g K N v t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat}
variable (R : D.Expansion) (origin : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (edge : Edge v→Bool)
    (q : Lens g) (f : R.Both origin s edge)
    (label : (i : Fin g)→Fin (F i).order→Fin v)

noncomputable def readSide (i : Fin g) (u : Face) :=
  ((D.atGuest i).map fun a =>
    ((R.roster i u q.path a).map fun y =>
      ((List.finRange (R.table origin s edge a).free).map fun x =>
        f i u a x y (label i y)).sum).sum).sum

noncomputable def collected :=
  (q.places.map fun i =>
    R.readSide origin s edge q f label i .primary+
      R.readSide origin s edge q f label i .secondary).sum

theorem read_exact (B : D.Costed t N L) (i u) :
    ((D i).anchors.map (fun z => R.sitePost origin s edge i u q.path (f i u) z (label i z))).sum =
    R.readSide origin s edge q f label i u := by
  simpa only [ite_true,readSide,period,AtomTemplate.siteSum] using
    R.sitePost_eval origin s edge B i u q.path (f i u) (label i) (fun _ => true)

theorem ledger (B : D.Costed t N L) (crop : D.Recrop U) :
    ((List.finRange g).map fun i =>
      ((U i).anchors.map fun a => R.invoice origin s edge q f i a (label i a)).sum).sum=
      R.collected origin s edge q f label := by
  rw [invoice,Lens.regroup,collected]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [←crop.anchors,bothSides]
  rw [rat_sum_map_add,R.read_exact origin s edge q f label B,
    R.read_exact origin s edge q f label B]

theorem collected_exact {r : Nat} {Z : List (Fin v)} (A : U.Scaffold v)
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r)) (B : D.Costed t N L)
    (crop : D.Recrop U) (keep : A.extendsOld O label)
    {w : ChargeRow F} {C : Rat}
    (price : Dominated (R.invoice origin s edge q f) w C) (off : U.offHubs w) :
    let b := R.invoice origin s edge q f
    R.collected origin s edge q f label=
      A.skelScore b+A.paidScore O b+Scaffold.newScore U b label := by
  rw [←R.ledger origin s edge q f label B crop]
  exact price.at_labels A O off keep

end BHPT.AtomPrep.AtomDecomposition.Expansion
