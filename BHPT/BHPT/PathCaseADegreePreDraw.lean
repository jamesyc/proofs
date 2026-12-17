module
public import BHPT.PathCaseADegreePaint
public import BHPT.TerminalOrdinaryPreDraw

@[expose] public section

/-! Construct the P degree observer before the paint outcomes are
seen: only the original job/source laws, canonical marked positions,
scaffold mask and price law determine its coefficients. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary BulkPattern AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (S : SeatPlan R v)
variable (mark : Fin D.jobs.length→Nat→Bool)

noncomputable def pathPlainWeight (y : Fin v) (i : Fin g) : Rat :=
  ((D.atGuest i).map fun a => ((List.finRange _).map fun x : S.Seat a =>
    (if mark a x.val then 0 else (localDegree (BulkSeed.emptyRow (R:=R) (S.witness a) a) x:Rat))*
      (S.profile a x).first y).sum).sum

noncomputable def pathMarkedMass (i : Fin g) : Rat :=
  ((D.atGuest i).map fun a => ((List.finRange _).map fun x : S.Seat a =>
    indicator (mark a x.val)).sum).sum

open scoped Classical in
noncomputable def pathDegreeCoefficient (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (y : Fin v) (i : Fin g) : Rat :=
  ((if (sparse.ground H r).common i [y] then S.pathPlainWeight mark y i else 0)+
    S.pathMarkedMass mark i)/((v:Rat)*(v:Rat)*P.density (guestSlotPort i y,ink))

noncomputable def pathDegreeColumns (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (p : Rat) (p0 : 0≤p) (bounds : ∀ y i,Box (S.pathDegreeCoefficient mark P ink sparse H r y i) p) :=
  (List.finRange v).map fun y =>
    weightedGuestSlot y ink (S.pathDegreeCoefficient mark P ink sparse H r y) p p0 (bounds y)

theorem pathDegreeColumns_count (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (p : Rat) (p0 : 0≤p) (bounds : ∀ y i,Box (S.pathDegreeCoefficient mark P ink sparse H r y i) p) :
    (S.pathDegreeColumns mark P ink sparse H r p p0 bounds).length=v := by
  simp [pathDegreeColumns]

end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
variable (mark : Fin D.jobs.length→Nat→Bool)
    (fixed : ∀ a x,B.tagged M a x=mark a x.val)

include fixed in
theorem path_plain_from_seat (y : Fin v) (i : Fin g) :
    B.ideal i y (B.plainPathDegree M)=B.readSeat.pathPlainWeight mark y i := by
  unfold ideal total plainPathDegree SeatPlan.pathPlainWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only
  rw [fixed a x]
  unfold SeatPlan.profile SeatPlan.side
  dsimp only [readSeat]
  rw [B.shape]
  rfl

include fixed in
theorem path_marks_from_seat (i : Fin g) :
    B.markedNominal M i=B.readSeat.pathMarkedMass mark i := by
  unfold markedNominal total SeatPlan.pathMarkedMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only
  rw [fixed a x]

include fixed in
theorem path_coeff_fixed (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a) (z : Fin v) :
    B.pathDegreeCoeff M z=
      S.pathDegreeCoefficient mark B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach z := by
  funext i
  unfold pathDegreeCoeff pathDegreeMass SeatPlan.pathDegreeCoefficient degreeKeep
  rw [B.path_plain_from_seat M mark fixed,B.path_marks_from_seat M mark fixed,B.read_seat_eq S rate laws]

include fixed in
theorem path_degree_registered (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a) (z : Fin v) (p : Rat) (p0 : 0≤p)
    (cap : ∀ y i,Box (S.pathDegreeCoefficient mark B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y i) p) :
    B.pathDegreeObserver M z p p0 (fun i => B.path_coeff_fixed M mark fixed S rate laws z ▸ cap z i) ∈
      S.pathDegreeColumns mark B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach p p0 cap := by
  apply List.mem_map.mpr
  refine ⟨z,List.mem_finRange _,?_⟩
  unfold pathDegreeObserver
  congr 1
  exact (B.path_coeff_fixed M mark fixed S rate laws z).symm

end BHPT.AtomPrep.PinMerge.BulkBoard
