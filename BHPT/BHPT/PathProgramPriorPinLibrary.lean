module
public import BHPT.PathProgramPriorTuples
public import BHPT.PathCaseALibraryIdentity

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => hostOrder n
local notation "Paint" => T.bulkPaint A.Z.steps B.scale
local notation "seat" => A.working c0 cut s stock fine
local notation "Writers" => A.priorWriters s c0 stock cut fine

/-- Built before M, from the same working law and unchanged original
roster that specify the canonical path catalogue. -/
noncomputable def priorPinLibrary : PinLibrary Paint where
  ink := SColorScale.ink
  roster := A.X.hub
  reach := A.X.bound.radius
  ground := A.X.scaffoldPalette.ground A.X.hub A.X.bound.radius
  floor := G.jointFloor
  positive := G.joint_floor.1
  small := prior_joint_small c0 prices
  supply := T.ink_supply A.Z.steps B.scale _
  p := (seat).p
  writers := Writers
  amp := pathAmp c
  one := (amp c).1

local notation "Lib" => A.priorPinLibrary s c0 stock cut fine B T prices

theorem prior_pin_library_enrollment (v2 : 2≤N) (rank : K+1≤N)
    (W Y : Nat) (w3 : 3≤W)
    (room : (Y:Rat)*((pathAmp c)^3*G.jointFloor⁻¹)≤(W:Rat))
    (low : ∀ h∈A.X.hub,N≤Y*h.pins) :
    ((Lib).columns K (A.offer c0 B T)).length≤N^(3*K+8) ∧
      ∀ q∈(Lib).columns K (A.offer c0 B T),q.arity+1≤W ∧ q.Calibrated W ∧
        q.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have r : prepRadius A.Z≤A.X.bound.radius := by rw [A.frame.radius];omega
  exact (Lib).path_pin_library_eligible (K:=K) (A.offer c0 B T) v2 rank
    (A.prior_hubs_count s v2) (Nat.le_of_eq (A.prior_writers_count s c0 stock cut fine))
    (prepRadius A.Z) Y W r w3 low room

theorem prior_pin_library_listed (H : BulkBoard A.R N 5)
    (p : H.p=(seat).p) (law : ∀ a,(H.cell a).source=(seat).law a) :
    H.Listed (Writers) := by
  refine ⟨p,fun i=>?_⟩
  have trials : TrialBounds (H.cell i).source (seat).p := by rw [←p]; exact (H.cell i).trials
  refine ⟨trials,?_⟩
  unfold priorWriters
  apply PathJointBook.working_writer_mem _ _ _ _ _ _ _ (A.R.pinType A.X i) _ trials
  rw [law i]
  rfl

theorem prior_pin_library_same_board (H : BulkBoard A.R N 5)
    (paint : H.paint=Paint) (ink : H.ink=SColorScale.ink) (roster : H.bank.roster=A.X.hub)
    (reach : H.reach=A.X.bound.radius) (palette : H.sparse=A.X.scaffoldPalette)
    (floor : H.floor=G.jointFloor) (ampEq : H.amp=pathAmp c) :
    HEq (H.library (Writers)) (Lib) := by
  apply PinLibrary.same_static_hetero _ _ paint ink roster reach _ floor rfl HEq.rfl ampEq
  change HEq (H.sparse.ground H.bank.roster H.reach)
    (A.X.scaffoldPalette.ground A.X.hub A.X.bound.radius)
  rw [palette]
  generalize H.bank.roster=q at roster ⊢
  generalize H.reach=r at reach ⊢
  subst q r
  rfl

theorem prior_pin_profile_alignment (H : BulkBoard A.R N 5)
    (offer : BulkHubOffer H.paint A.X.hub) (profile : offer.profile=A.J.pin.O)
    (law : ∀ a,(H.cell a).source=(seat).law a)
    (small : PinFill.base N (admissionLimit (2*hubQuota w K N))
      (primaryMax c+primaryMin c/2)≤1/4) :
    BulkReport.Aligned (B:=H) A.X offer (PinFill.cost N (admissionLimit (2*hubQuota w K N))
      (primaryMax c+primaryMin c/2)) := by
  have e := (primary_floor_ranges c0).2.2.2.2
  have q : 0<primaryMin c/2 := Rat.mul_pos e.1 (Rat.inv_pos.mpr (by decide))
  have one : primaryMin c/2≤1 := by have := e.2.1; simp only [Rat.div_def]; grind only
  have m1 : 1≤primaryMax c+primaryMin c/2 := by have := e.2.2; grind only
  intro i x eq
  rw [profile,law i]
  unfold working
  change ProfileNear (A.J.pin.O x)
    ((A.tiltBook c0 cut s stock fine).cutLaw _ q one m1 (A.R.pinType A.X i)).first _
  rw [eq]
  exact (A.tiltBook c0 cut s stock fine).path_pin_near q one m1 x small

end BHPT.AtomPrep.Parity.PathOpening
