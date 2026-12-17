module
public import BHPT.PathProgramUnifiedMarked
public import BHPT.PathProgramTrueMarket
public import BHPT.PathProgramLiteralMarketCutoff
public import BHPT.PathProgramPaidLaunchBudget

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathUnifiedSetup
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening Binary RawThin BulkSnapshot ParityOrientation
variable {c h n g : Nat} {U : Orders c (pathSeed c) h} {goal : Rat} (X : PathUnifiedSetup U goal)
    {F : Family g} {P : (i : Fin g)→BarePacking (F i)} (s : NormalStock n F)
    (stock : hostBudget n≤162*c*bareStock F P) (fine : pathTiltSeed c≤h)
    (Y : X.Ready n)
local notation "N" => (hostOrder n)
local notation "τ0" => X.pre.pressure.tiny
local notation "a0" => X.prices.apos
local notation "c0" => X.base
local notation "l0" => X.sizes.lpos
local notation "Factor" => (windowFactor (pathAmp c) (pathFloor c X.a) (1/2))
variable (D : X.Draw s stock fine Y)
local notation "R" => (D.A.native_rails D.prices s l0 τ0 X.factor X.L X.sizes.thin X.sizes.native
  Y.native (topCut X.w X.K N))
local notation "D₀" => (2*hubQuota X.w X.K N)
local notation "B" => (D.master.bank)
local notation "T" => (D.A.markedTargets c0 Y.fill s stock fine D.prices Y.area B)
local notation "Q" => (D.master.trace)
local notation "P₀" => (X.pre.invoices X.post c0 a0)
local notation "pt" => (P₀).2.2.2.2.2.2.1
local notation "dt" => (P₀).2.2.2.2.2.1
local notation "t1" => (Rat.le_trans X.pre.pressure.tau X.pre.pressure.one)
local notation "d1" => (Rat.le_trans dt t1)
local notation "e1" => (Rat.le_trans D.A.frame.tape.loss (Rat.le_trans pt t1))
local notation "p0" => (X.post.pressure)
local notation "u0" => (X.pre.pressure.pin)
set_option quotPrecheck false
local notation "μ0" => (show (0:Rat)<1/2 by decide +kernel)
local notation "S₀" => (D.A.screen_package τ0 X.sizes.chi (Rat.le_trans (by decide) X.sizes.precision) Y.screen)
local notation "S₁" => (X.wide s stock fine Y D)
local notation "pair" => (topCut X.w X.K N)
local notation "args" => (fun (_ : Fin g) (_ : Fin N)=>true)
set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option Elab.async false
local notation "Run" => (X.walk s stock fine Y D)
local notation "Cap" => (thinLoad N X.L)
local notation "H" => (D.A.priorBoard s c0 stock Y.fill fine B T D.prices l0 (Q).m (Run).held.paid
  pair Cap Cap (Run).run.tape (Run).run.hit (Run).run.live (Run).window)
local notation "Ch" => (D.A.S.pathChanges D.A.C D.A.high D.A.ok (D.A.S.expand_clean D.A.C D.A.high D.A.ok) H)
local notation "Inst" => ((Run).run.Y.install D.A.S.sound ((Run).run.hit.length_done (Run).run.tape).2)
local notation "Sc" => (MasterSettlement.scope D.A s c0 stock Y.fill fine B T D.prices l0 (X.log Y)
  args D.A.noSpine (D.A.quotaRate X.a) Q R (P₀).1 d1 e1 a0 τ0 u0 _ _ Run)
local notation "Watch" => ((H).withDegrees (D.A.rows.markWatches (RawThin.raw (Q).outer.tape) ((H).tagged Ch)))
open CPanel Engine
local notation "Capt" => (D.A.joined_capture_on_board s c0 stock Y.fill fine B T D.prices l0 (X.log Y)
    args D.A.noSpine (D.A.quotaRate X.a) Q R (P₀).1 d1 e1 a0 τ0 u0 S₀ S₁ Run)
local notation "Roles" => (X.post.roles _ D.A.frame.tape.loss D.A.Z.loss_pos)
local notation "amt" => (D.A.rate_bounds D.prices a0 X.prices.small)
local notation "small" => (Rat.le_trans X.pre.before X.pre.small)
local notation "radius" => (pathPanel D₀ (prepMask X.w X.K N) D.A.X.bound.radius)
local notation "eτ" => (Rat.le_trans D.A.frame.tape.loss pt)
local notation "Ylabel" => (Run).run.Y.cur.label
local notation "Ext" => (D.A.S.exterior_from_scoped D.A.C D.A.high D.A.ok Inst H Ch Sc)
local notation "ω₀" => (RawThin.raw (Q).outer.tape)
local notation "den" => (N:Rat)
local notation "M" => D.A.X.columnCap
local notation "cl" => (P₀).2.2.2.2.1
local notation "ta" => (P₀).2.2.2.1

include X s stock fine Y D in
set_option maxHeartbeats 13000000 in
theorem finish_true_B (V : (H).Built Ch (Q).m.k Watch X.τ) (gcap : goal≤pathPostGoal U) (big : pathLiteralCOrder U≤n)
    (scatter : ∀ x y : Fin (hostOrder n),x≠y→(tickets D.A.C).countP (actualPairHit (Ext V) x y)≤fourthUp N+11)
    (Z : D.A.deck.batch.Ports (Ext V))
    (I : LeafRoster.BReceipt (L:=D.A.deck.batch.roster (Ext V) Z) («H»:=((Ext V)).residual) (OddActual.allEnds (Ext V))
      (2*(M+1)) (twoPay N X.z))
    (market : BMarket I.residual I.free D.A.rows.first D.A.rows.second D.A.rows.third
      (pathRatio U n) D.A.seatRate (64*X.z*den))
    {r : Nat} (rs : (r:Rat)≤4*X.z*den)
    (adj : ∀ x,edits (List.finRange N) (AdjBit (rawGraph ω₀) x) (AdjBit I.residual x)≤r)
    (cols : ∀ x,edits (List.finRange g) (fun i=>rawAllowed ω₀ i x) (fun i=>I.free i x)≤r)
    (away : ∀ i x,I.free i x=true→¬rosterHome D.A.X.hub i x) :
    Nonempty (Packing n F) := by
  let J := D.A.deck.batch.after (Ext V) Z I
  let marks := X.marked s stock fine Y D
  have ids := D.A.prior_board_ids s c0 stock Y.fill fine B T D.prices l0
    (Q).m (Run).held.paid pair Cap Cap (Run).run.tape (Run).run.hit (Run).run.live (Run).window
  have hear : D.A.rows.markWatches (raw (Q).outer.tape) ((H).tagged Ch)⊆Watch :=
    fun _ h=>List.mem_append_left _ h
  have meter : BulkBoard.meterGap X.τ (12*X.τ) D.G.jointFloor X.δ D.A.Z.loss X.τ≤X.z := by
    rw [D.prices.floor]
    exact X.pre.gap X.δ dt D.A.Z.loss eτ X.τ Rat.le_refl
  have gap := Rat.mul_le_mul_of_nonneg_left meter (Rat.natCast_nonneg (a:=N))
  rw [Rat.mul_comm (N:Rat) X.z] at gap
  have host : 3≤X.z*(N:Rat) := X.host Y
  have d1' : pathRatio U n≤1 := (U.path_density_unit D.A.big).2
  have read := D.A.paid_endpoint_reads s c0 stock Y.fill fine B T D.prices l0 (X.log Y)
    (D.A.priorPairPortfolio s c0 stock Y.fill fine B T D.prices l0 (X.log Y)) args D.A.noSpine
    (D.A.quotaRate X.a) Q H marks V hear rfl rfl ids.1 ids.2.1 Inst Sc J rfl I.free
    (Rat.le_of_lt X.prices.zpos) a0 X.prices.small X.prices.order host d1' gap rfl away rs adj cols
  have budget := D.A.paid_launch_budget Inst H Ch Sc V Z I s
  have closed := D.A.paid_launch_closed Inst H Ch Sc V Z I
  have goalFit : 128*X.z≤pathPostGoal U := Rat.le_trans X.prices.endpoints gcap
  obtain ⟨done⟩ := D.A.finish_paid_market_at_order rfl (⟨0, by unfold hostOrder; omega⟩ : Fin N) I.free market read
    (D.A.seat_floor) budget closed s.upper c0 scatter goalFit big
  exact ⟨D.A.deck.batch.finish (Ext V) Z I done (D.A.S.clear D.A.C D.A.ok)⟩

end BHPT.AtomPrep.Parity.PathUnifiedSetup
