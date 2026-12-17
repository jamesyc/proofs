module
public import BHPT.PathProgramActualReportPeak
public import BHPT.PathProgramActualArrival
public import BHPT.PathProgramFreshInputs

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun PinSample
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "crop" => (A.S.trim A.C A.high A.ok)
variable (M : BulkSelection (A.offer c0 B T))
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (A.offer c0 B T).mask=
  A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
variable {q : List (List (M.namedStock rfl).Copy)} (paid : Joint (M.namedStock rfl).stock q)
    (pair cap bonus : Nat)
local notation "alloc" => (FrozenHubCopies.allocation (M.namedStock rfl) paid)
local notation "start" => (A.X.chargedAnchors alloc r pair cap)
local notation "pRun" => (2*C₀^4/(N:Rat))
variable (run : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat))
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (A.X.oldSlots ((M.namedStock rfl).allocation paid))
      (A.X.oldEdges ((M.namedStock rfl).allocation paid))}
    {tr : Trace (hostOrder n)} (hit : run.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair cap bonus)
    {δ e εb μ : Rat}
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
variable (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
  (M.namedStock rfl).actualState M.σ δ e εb μ)
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win)

local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub A.X.bound.radius)
local notation "AP" => (A.priorPaint B T)
local notation "ink" => SColorScale.ink



local notation "k₁" => (prepRadius A.Z)
local notation "D₀" => (2*hubQuota w K N)
local notation "width" => (Program.pathRailWidth N w K l r D₀ pair cap bonus)
local notation "stat" => (pathSkeleton w K N+(D₀+1)^r)
local notation "mask" => (pathOld w K N A.X.columnCap)
local notation "Tuples" => (A.priorTuples s c0 stock cut fine B T prices)
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Snap" => (A.priorSnapshot B T c0)
local notation "rate" => (A.rate c0 cut s stock fine)
local notation "α" => (pathAmp c)
local notation "v0" => (Nat.succ_pos (2*n))

theorem prior_board_sparse : (H).Sparse := by
  intro x
  change (A.X.scaffoldPalette.forbidden x).length≤max D₀ (prepMask w K N)+2*(max D₀ (prepMask w K N)+1)^r
  exact Nat.le_trans (A.frame.thin x) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_right ..))

theorem prior_board_report_peaks {Γ : Rat} (hc : G.jointFloor⁻¹*α^2≤Γ) :
    (H).floor⁻¹*(H).amp≤Γ ∧ (H).floor⁻¹*(H).amp^2≤Γ := by
  change G.jointFloor⁻¹*α≤Γ ∧ G.jointFloor⁻¹*α^2≤Γ
  have k := (amp c).1
  have a0 := Rat.le_trans (by decide : (0:Rat)≤1) k
  have y := Rat.mul_le_mul_of_nonneg_right k a0
  rw [Rat.one_mul,show α*α=α^2 by grind only] at y
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_left y (Rat.le_of_lt (Rat.inv_pos.mpr G.joint_floor.1))) hc,hc⟩

set_option maxHeartbeats 5000000 in
theorem prior_board_read_original_anchors
    (e0 : 0≤e) {β : Rat}
    (read : ∀ t∈Tuples,Box (scoreOf (t.colorRows (Paint).stock st) M.σ -
      t.predictedTaggedMass (Paint).bank (Paint).rounds (Paint).stock
        (allNativePorts N g) (Paint).keepRate)
      (3*δ+((N^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e))))
    (fee : threeError N C₀ δ e stat mask≤β)
    (room : rowLoss N width C₀ β≤(N:Rat)/2) :
    ThreeRows H AP k₁ β ∧
      ∀ i,(H).AllRows AP k₁ width i pRun
        (BulkBoard.quoteCost N C₀ α δ e width stat mask (H).radius pRun) := by
  let J := H
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have eq := A.prior_board_seed s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have law : ∀ a,(J.cell a).source=(Seat).law a := fun i=>congrFun (congrArg BulkSeed.law eq) i
  have h0 : 0≤C₀ := Rat.add_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))
  have sub : fullError N C₀ δ e stat mask≤threeError N C₀ δ e stat mask := by
    unfold fullError threeError
    have h₁ : stat+2*mask≤stat+3*mask := by omega
    have m := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h₁) h0
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))))
  have ready : fullError N C₀ δ e stat mask*(N:Rat)+(width:Rat)*C₀^4≤(N:Rat)/2 :=
    Rat.le_trans (rat_add_le (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans sub fee) Rat.natCast_nonneg) Rat.le_refl) room
  let z : Fin N := ⟨0,v0⟩
  have heard := (A.prior_tuple_reads s c0 stock cut fine B T prices st M.σ δ e e0 read).2 z
  have card := heard.three_rows J (Nat.le_refl k₁) rfl ids.1.symm ids.2.1.symm A.prior_base_sum
    (A.fresh_slot_budget B T) (A.fresh_edge_budget B T) fee
  have read' : ∀ t∈Tuples,Box (scoreOf (t.colorRows (Paint).stock J.status) J.tape -
      t.predictedTaggedMass (Paint).bank (Paint).rounds (Paint).stock
        (allNativePorts N g) (Paint).keepRate)
      (3*δ+((N^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e))) := by rw [ids.1,ids.2.1];exact read
  have js (i : Fin g) : (A.X.occupied i).length+(A.X.bound.fixedDegree+1)^r≤stat := by
    rw [A.frame.degree,Scaffold.occupied,List.length_map]
    exact Nat.add_le_add_right (A.path_skeleton i) _
  exact ⟨card,A.prior_native_report_quotes s c0 stock cut fine B T prices J rfl rfl rfl rfl rfl rfl law rfl
      e0 read' js (fun z=>Nat.succ_le_succ (A.X.physical_skeleton_degree (pathSkeleton w K N) A.path_skeleton z)) ready (A.prior_board_sparse s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win)⟩

end BHPT.AtomPrep.Parity.PathOpening
