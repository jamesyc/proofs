module
public import BHPT.PathProgramWorkingLaw
public import BHPT.PathCaseAActualSeatArea

@[expose] public section

/-! Only the *lower* palette rate must be common.  The tilted laws
naturally have a slightly larger upper envelope than the original pin bank. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
open Decomp Coins Nibble PinMerge PinColor Binary
variable {v g K n E : Nat} {F : Family g} {U : AtomDecomposition F K}
    {X : U.Scaffold v} {D H : Rat} (v0 : 0<v)
    {J : RosterJointBook X.hub n E D H (rosterLoadProfile X.hub n v0)}
    {G : PColorScale} (B : X.PathSourceBank J G)

theorem tilted_slot_area {H' : Rat} (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (order : v=2*n+1) (size : ∀ i,(F i).order≤n+1)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D) (D1 : D≤1)
    (limits : ∀ a,(seat.law a).Envelope κ H')
    (pay : 2≤(κ-G.κ)*(v:Rat)) (i : Fin g) (y : Fin v) :
    nativePinMass B.bank (guestSlotPort i y)+seat.demand i y≤1-G.κ/2 := by
  have h := SSeat.paid order κ0 (Rat.le_trans κD D1) (C.path_seat_capacity X size i) pay
  rw [Rat.natCast_add,Rat.mul_add] at h
  exact Rat.le_trans (PinToll.add (J.pin_slot_bound X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass κD D1 i y) (seat.area limits i y)) h

/-- The P paint targets are fixed before the draw by actual old
pin prices and the uncensored working ordinary seat plan. -/
noncomputable def path_targets_from_tilt {H' : Rat} (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (order : v=2*n+1) (n0 : 0<n) (size : ∀ i,(F i).order≤n+1)
    (D0 : 0<D) (D1 : D≤1) (rem : G.δ≤D)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D)
    (limits : ∀ a,(seat.law a).Envelope κ H')
    (pay : 2≤(κ-G.κ)*(v:Rat)) :
    PColorTargets B.bank G :=
  PColorTargets.fromRoster order v0 n0 D0 J X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass G rem seat.demand seat.nonneg (B.tilted_slot_area v0 C R seat order size κ κ0 κD D1 limits pay)

end BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank


namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary
variable {g n c d h v w K k l : Nat}

def pathAreaCutoff (c : Nat) := natCeil (2/pathKappa c)

theorem path_area_paid (c0 : 0<c) (large : pathAreaCutoff c≤v) :
    2≤(prepKappa c-pathKappa c)*(v:Rat) := by
  have q := (primary_floor_ranges c0).2.2.2.2.1
  have p : 0<pathKappa c := by unfold pathKappa prepKappa; simp only [Rat.div_def];grind only
  have a := Rat.le_trans
    (natCeil_between (2/pathKappa c) (Rat.le_of_lt (Rat.mul_pos (by decide)
      (Rat.inv_pos.mpr p)))).1 (Rat.natCast_le_natCast.mpr large)
  have t := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at t
  rw [show prepKappa c-pathKappa c=pathKappa c by unfold pathKappa; simp only [Rat.div_def]; grind only,
      Rat.mul_comm]
  exact t

namespace PathOpening
variable {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (cut : pathFillCutoff w K c≤hostOrder n)
    (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)
    (fine : pathTiltSeed c≤h) (prices : PathPrices U n a ζ G)

include s in
theorem guest_sizes (i : Fin g) : (A.deck.batch.family i).order≤n+1 :=
  Nat.le_trans (Nat.le.intro (A.deck.batch.rows i).size) (s.order i)

include c0 s prices in
theorem bank_exists : Nonempty (A.X.PathSourceBank A.J G) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  A.X.path_source_bank_exists A.J G rfl (A.guest_sizes s) d.1 d.2.1
    prices.physical prices.slots prices.margin

noncomputable def targets (area : pathAreaCutoff c≤hostOrder n) (B : A.X.PathSourceBank A.J G) :
    PColorTargets B.bank G :=
  let d := (primary_floor_ranges c0).2.2.2.2
  B.path_targets_from_tilt (Nat.succ_pos _) (A.S.trim A.C A.high A.ok) A.R
    (A.working c0 cut s stock fine) rfl s.positive (A.guest_sizes s) d.1 d.2.1
    (by rw [prices.delta];exact Rat.le_refl)
    (prepKappa c) (by have := d.1;unfold prepKappa;simp only [Rat.div_def];grind only)
    (by have := d.1;unfold prepKappa;simp only [Rat.div_def];grind only)
    (A.working_caps c0 cut s stock fine)
    (by rw [prices.kappa]; exact path_area_paid c0 area)

include c0 prices in
theorem source_bands (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (p : π≤ζ) (z : 0<ζ) :
    ∀ h∈A.X.hub,Box ((h.pins:Rat)⁻¹*expectation (T.bulkPaint A.Z.steps B.scale).keepRate
      (allNativePorts (hostOrder n) g)
      ((T.bulkPaint A.Z.steps B.scale).bank.forecast A.Z.steps (rosterHubTest h))-(1+G.ζ)) (G.ζ/2) := by
  have m := (primary_floor_ranges c0).2.2.2.2.2.2
  refine B.path_source_bands T A.Z.steps (Nat.succ_pos _) (by grind only) _ A.frame.low
    (by rw [prices.zeta];exact z) (prepCoeff w K) 10 ?_ ?_ A.frame.poly ?_ ?_
  · unfold prepCoeff scaffoldMultiplier terminalScaffoldCoefficient; omega
  · rw [A.frame.degree];exact Nat.le_refl _
  · rw [prices.zeta];exact A.frame.tape.incoming.guard
  · rw [prices.zeta]
    exact Rat.le_trans A.frame.tape.bit
      (Rat.mul_le_mul_of_nonneg_right (by simp only [Rat.div_def];grind only) Rat.natCast_nonneg)


include c0 cut stock s fine prices in
theorem source_targets (area : pathAreaCutoff c≤hostOrder n) (p : π≤ζ) (z : 0<ζ) :
    ∃ (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G),
      T=A.targets c0 cut s stock fine prices area B ∧
      ∀ h∈A.X.hub,Box ((h.pins:Rat)⁻¹*expectation (T.bulkPaint A.Z.steps B.scale).keepRate
        (allNativePorts (hostOrder n) g)
        ((T.bulkPaint A.Z.steps B.scale).bank.forecast A.Z.steps (rosterHubTest h))-(1+G.ζ)) (G.ζ/2) := by
  obtain ⟨B⟩ := A.bank_exists c0 s prices
  exact ⟨B,_,rfl,A.source_bands c0 prices B _ p z⟩

end PathOpening
end BHPT.AtomPrep.Parity
