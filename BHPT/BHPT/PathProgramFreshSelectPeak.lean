module
public import BHPT.PathCaseAOriginalChoicePeak
public import BHPT.PathProgramFreshInputs

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun Program
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ u τ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (l0 : 1≤l) (c0 : 0<c)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "Ord" => SColorScale.ink.ordinaryEdge
local notation "Offer" => (A.offer c0 B T)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Uncut" => (A.S.uncut_costed l0)
local notation "Snapshot" => (A.priorSnapshot B T c0)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "r" => A.X.bound.radius
local notation "ink" => SColorScale.ink
local notation "H" => (primaryMax c)
local notation "rho" => G.jointFloor
local notation "ampC" => (pathAmp c)

variable (M : BulkSelection (A.offer c0 B T))
    (seat : SeatPlan A.R (hostOrder n))
    (tests : BulkSeed.Tests A.R (hostOrder n))
    (mark : Fin (A.S.trim A.C A.high A.ok).body.jobs.length→Nat→Bool)

set_option quotPrecheck false
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
local notation "tags" => ((aux (A.priorPaint B T)).tags st M.σ)
local notation "Bank" => (M.namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
local notation "Seed" => (A.X.pathPriorSeed A.R Offer M ink r (seat).p (seat).law (seat).trials)
local notation "V" => (BulkSeed.withPathDegree (BulkSeed.withSpurParents (BulkSeed.withPathSlots tests mark) mark) mark)


local notation "Charge" => (pathFreshScale c a)
local notation "prob" => (2*(chart)^4/(N:Rat))
local notation "small" => (prepRadius A.Z)
local notation "J" => (pathSkeleton w K N+(D₀+1)^r)
local notation "Old" => (pathOld w K N A.X.columnCap)
variable {q : List (List (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (payQ : PinSample.Joint (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
    (pair hostCap slack : Nat)
local notation "Start" => (A.X.chargedAnchors ((Bank).allocation payQ) r pair hostCap)
local notation "T₀" => (BulkSeed.withSpurParents (BulkSeed.withPathSlots tests mark) mark)

include payQ in
set_option maxHeartbeats 4500000 in
theorem select_fresh_with_peak {Γ : Rat}
    (a0 : 0<a) (fit : Fits n A.deck.batch.family)
    (R : A.S.D.Ready (fun i=>(A.S.plans i).lowCut) w N (k+5) ε Γ)
    (e0 : 0<ε) (τ0 : 0<τ)
    (lcheap : w≤(max 2 (Nat.log2 (hostOrder n)))^2)
    (width : ∀ y,(T₀ y).length+1≤N^k)
    (v2 : 2≤N) (k4 : 4≤k+5)
    (pair0 : 0<pair) (host0 : 0<hostCap) (chrg : topCut w K N+1≤slack)
    (start : (Start).ShortReady A.X.hub r pair hostCap slack)
    (initial : ∀ y,w*labelMultiplicity (A.X.initialCharges ((Bank).allocation payQ)) y
      ≤(8+loadMultiple Charge)*N)
    (solvent : (8+loadMultiple Charge)*N+taxLimit N Charge≤w*hostCap)
    (room : 2*Charge≤N)
    {β : Rat}
    (fee : threeError N chart δ A.Z.loss J Old≤β)
    (middle : rowLoss N (pathRailWidth N w K l r D₀ pair hostCap slack) chart β≤(N:Rat)/2)
    (z : Fin N) (writers : List (BulkWriter N seat.p))
    (heard : (Snapshot).Heard (hubIncidence (rosterHome A.X.hub)) small z writers K ampC δ A.Z.loss st M.σ)
    (seatRate : (N:Rat)*seat.p≤ampC)
    (alarm : bulkAlarmCutoff K (k+5) ε Γ≤N)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) Charge 1)≤N)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*(chart)^3))≤N)
    (ph : nativeSignedCutoff 4 τ (pairCharge (5*K) Charge (rho⁻¹*ampC))≤N)
    (pd : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(rho⁻¹*ampC*(chart)^3)))≤N)
    (other : (E : NativeAnchorRun A.S.sound prob Start (Start).cur.todo)→List E.Alarm)
    (otherToll : ∀ E,((other E).map Alarm.cost).sum≤1/4) :
    let geo := A.prior_geometry s l0 R.log_min
    let price := geo.2.2.2.1
    let direct := geo.2.2.2.2
    let bound := (Snapshot).bounded st M.σ
    let terms := A.fresh_degree_terms fit c0 a0 prices R.log_min room
    let supply := T.ink_supply A.Z.steps B.scale (A.X.scaffoldPalette.ground A.X.hub r)
    let α0 := Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1
    let extra := fun (E : NativeAnchorRun A.S.sound prob Start (Start).cur.todo)=>
      seat.pathFreshObservedWithPairs (A.X.scaffoldPalette.ground A.X.hub r) Paint ink st M.σ E
        (Start).cur.todo_balanced Cut Uncut (Crop).recrop supply G.joint_floor.1 α0 seatRate
        tags bound small price direct τ0 terms.lawful terms.rate ph pd e0 R alarm mark Seed
    ∃ E : NativeAnchorRun A.S.sound prob Start (Start).cur.todo,∃ Y tr,∃ _hit : E.Reaches Y tr,
      E.Consistent (fun P=>P.ShortReady A.X.hub r pair hostCap slack)
        (fun P i h rr=>rr.tags=tags ∧ rr.charge=anchorCharge A.S.D i ((A.S.D i).current (P.cur.A i).1 h)) ∧
      Y.ShortReady A.X.hub r pair hostCap slack ∧
      A.X.extendsOld ((Bank).allocation payQ) Y.cur.label ∧
      PaintedNew (aux (A.priorPaint B T)) st M.σ Y ∧
      (∀ y,labelMultiplicity Y.cur.S.charges y<Y.cur.S.hostCap) ∧
      (∀ i y,∀ o∈V y,BulkSeed.NewScore (((Seed).atSlot i y o).onOriginal A.S.D) E Y tr A.S.D ε Γ) ∧
      (∀ i y z,BulkSeed.NewScore (((Seed).atEdge i y z).onOriginal A.S.D) E Y tr A.S.D ε Γ) ∧
      (∀ i y z,BulkSeed.NewScore (((Seed).pathOrdinaryPair mark i y z).onOriginal A.S.D) E Y tr A.S.D ε Γ) ∧
      (∀ x∈E.originalLowerMenu A.R Cut Uncut (Crop).recrop price direct small A.X.hub tags bound
        (Start).cur.todo_balanced terms.lawful terms.rate τ0 lh ld,x.fail Y tr=false) ∧
      (∀ x∈extra E,x.fail Y tr=false) ∧ (∀ x∈other E,x.fail Y tr=false) := by
  intro geo price direct bound terms supply α0 extra
  have rk : 2*small≤r := by rw [A.frame.radius,Nat.two_mul]; exact Nat.le_refl _
  let cost := A.S.path_choose_native_fresh_with_peak A.X M rfl payQ A.R R.positive l0 s.upper small pair hostCap slack
    D₀ J Old rk pair0 host0 A.incidence start chrg (A.freshPaint B T) Snapshot z writers heard A.prior_base_sum
    (A.fresh_slot_budget B T) (A.fresh_edge_budget B T) fee middle ink seat.law seat.trials T₀ mark
    R width e0 alarm Cut (Crop).recrop price direct Charge terms A.frame.sc lcheap τ0 lh ld v2 initial solvent
  have pay (E : NativeAnchorRun A.S.sound prob Start (Start).cur.todo) :
      (((extra E)++(other E)).map Alarm.cost).sum≤1/2 := by
    rw [List.map_append,List.sum_append]
    have h := seat.path_fresh_pairs_tight_room (A.X.scaffoldPalette.ground A.X.hub r) Paint ink st M.σ E
      (Start).cur.todo_balanced Cut Uncut (Crop).recrop supply G.joint_floor.1 α0 seatRate
      tags bound small price direct τ0 terms.lawful terms.rate ph pd e0 R alarm mark Seed v2 k4
    exact Rat.le_trans (rat_add_le h (otherToll E)) (by decide +kernel)
  obtain ⟨E,Y,tr,hit,live,valid,keep,fresh,real,rows,edges,source,ok⟩ := cost (fun E=>extra E++other E) pay
  have pass : ∀ x∈extra E,x.fail Y tr=false := fun x m=>ok x (List.mem_append_left _ m)
  have pairRead := seat.path_fresh_masked_paid (A.X.scaffoldPalette.ground A.X.hub r) Paint ink st M.σ E
      (Start).cur.todo_balanced Cut Uncut (Crop).recrop supply G.joint_floor.1 α0 seatRate
      tags bound small price direct τ0 terms.lawful terms.rate ph pd e0 R alarm mark Seed hit pass
  exact ⟨E,Y,tr,hit,live,valid,keep,fresh,real,rows,edges,pairRead,source,pass,fun x m=>ok x (List.mem_append_right _ m)⟩

end BHPT.AtomPrep.Parity.PathOpening
