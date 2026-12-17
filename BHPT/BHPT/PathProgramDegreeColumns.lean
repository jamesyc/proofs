module
public import BHPT.PathProgramMarkMenu
public import BHPT.PathProgramMarkedTargets

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (l0 : 1≤l)
local notation "N" => hostOrder n
local notation "V" => ((hostOrder n):Rat)
local notation "Wide" => (pathSamplerPrice w K c b (hostOrder n) a)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "rateD" => (3*pathAmp c/G.jointFloor/V)
local notation "ink" => SColorScale.ink.ordinarySlot

theorem degree_nonneg (c n : Nat) (G : PColorScale) : 0≤3*pathAmp c/G.jointFloor/(hostOrder n:Rat) :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_trans (by decide) (amp c).1))
    (Rat.le_of_lt (Rat.inv_pos.mpr G.joint_floor.1))) (Rat.le_of_lt
      (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))

include l0 in
theorem degree_caps (y : Fin N) (i : Fin g) :
    Box ((Seat).pathDegreeCoefficient A.mark Paint ink A.X.scaffoldPalette
      A.X.hub A.X.bound.radius y i) rateD := by
  have small := A.guest_sizes s i
  have size : (A.deck.batch.family i).order≤N := by unfold hostOrder;omega
  have vp : 0<V := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have bounds (j) (b) : (((Seat).law j).orient b).first y≤pathAmp c := by
    have z := ((Seat).trials j).point b y
    unfold EdgeLaw.onHost at z
    have bound := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt vp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt vp),Rat.mul_comm] at bound
    exact Rat.le_trans bound (A.rate c0 cut s stock fine)
  exact (Seat).path_degree_coefficient_cap A.mark (A.S.costed A.C A.high A.ok l0)
    i size Paint ink A.X.scaffoldPalette A.X.hub A.X.bound.radius y (pathAmp c) (amp c).1 bounds
    G.jointFloor G.joint_floor.1 (Rat.le_trans G.joint_floor.2.2.1 (T.path_degree_slot_floor _ _ i y))

noncomputable def degreeColumns :=
  (Seat).pathDegreeColumns A.mark Paint ink A.X.scaffoldPalette A.X.hub A.X.bound.radius
    rateD (degree_nonneg c n G) (A.degree_caps s c0 stock cut fine B T l0)

local notation "Menu" => (A.degreeColumns s c0 stock cut fine B T l0)

theorem degree_count : (Menu).length=N :=
  (Seat).pathDegreeColumns_count _ _ _ _ _ _ _ _ _

theorem degree_price (c n : Nat) (G : PColorScale) :
    2*(hostOrder n:Rat)*(3*pathAmp c/G.jointFloor/(hostOrder n:Rat)) =6*pathAmp c/G.jointFloor := by
  have p : 0<(hostOrder n:Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  simp only [Rat.div_def]
  grind only

variable (a0 : 0<a) (prices : PathPrices U n a ζ G)

include a0 prices in
theorem degree_eligible (b : Nat) :
    ∀ z∈Menu,z.arity+1≤pathSamplerPrice w K c b N a ∧
      z.Calibrated (pathSamplerPrice w K c b N a) ∧ z.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have W := (A.sampler_width c0 a0 b).1
  have fee : 2*V*rateD≤(pathSamplerPrice w K c b N a:Rat) := by
    rw [degree_price,prices.floor];exact W.room
  intro z hz
  have h := (Seat).path_degree_menu_calibrated A.mark Paint ink A.X.scaffoldPalette A.X.hub
    A.X.bound.radius rateD (degree_nonneg c n G) (A.degree_caps s c0 stock cut fine B T l0)
    _ fee s.upper z hz
  exact ⟨by rw [h.2.2.1];exact Nat.le_trans (by decide) W.low,h.1,h.2.1 _⟩


include s in
theorem degree_tariff :
    (g:Rat)*rateD≤6*pathAmp c/G.jointFloor := by
  have h := Rat.natCast_le_natCast.mpr s.upper
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (degree_nonneg c n G))
    (by rw [degree_price];exact Rat.le_refl)

set_option maxHeartbeats 900000 in
theorem degree_observed (D : BulkBoard A.R N 5) (M : D.Changes)
    (same : ∀ j x,D.tagged M j x=A.mark j x.val)
    (rate : D.p=(Seat).p) (laws : ∀ j,(D.cell j).source=(Seat).law j)
    (pnt : D.paint=Paint) (col : D.ink.ordinarySlot=ink)
    (sparse : D.sparse=A.X.scaffoldPalette) (hub : D.bank.roster=A.X.hub)
    (rad : D.reach=A.X.bound.radius)
    (depth : Nat) (keep : BulkKeep N g) (ω : PlanAddress (bulkPlanSize D.paint keep)→Bool)
    (status : D.status=(fun a => D.paint.bank.portState D.paint.rounds depth keep a ω))
    (δ e : Rat) (e0 : 0≤e)
    (read : ∀ y∈Menu,y.Read D.paint depth keep ω D.tape δ e) (y : Fin N) :
    Box (D.pathTwoPartPlan M y-(D.pathOrdinaryNominal M y-D.pathDegreeErase M y))
      ((V*V)*(3*δ+(6*pathAmp c/G.jointFloor)*e)) := by
  have caps (z i) : Box ((Seat).pathDegreeCoefficient A.mark D.paint D.ink.ordinarySlot
      D.sparse D.bank.roster D.reach z i) rateD := by
    rw [hub,pnt,col,sparse,rad]
    exact A.degree_caps s c0 stock cut fine B T l0 _ _
  have pos (i z) : 0<D.paint.density (guestSlotPort i z,D.ink.ordinarySlot) := by
    rw [pnt,col]
    have h := T.path_degree_slot_floor A.Z.steps B.scale i z
    have p := G.κ0
    grind only
  refine D.path_degree_same_p3_read M Seat A.mark same rate laws rateD (degree_nonneg c n G)
    caps Menu ?_ depth keep ω status pos δ e e0 _ (degree_tariff (G:=G) s) read y
  intro Y m
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
  refine List.mem_map.mpr ⟨z,hz,?_⟩
  change weightedGuestSlot _ _ _ _ _ _=weightedGuestSlot _ _ _ _ _ _
  grind only

end BHPT.AtomPrep.Parity.PathOpening
