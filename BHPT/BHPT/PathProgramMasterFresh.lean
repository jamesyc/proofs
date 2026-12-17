module
public import BHPT.PathProgramMasterOld
public import BHPT.PathProgramFreshSelectPeak

@[expose] public section

/-! Carry the same q, physical start, charged host list, and deposited
marked labels through one chronological choice. -/
namespace BHPT.AtomPrep.FamilyAnchorState
open AtomDecomposition Binary Nibble Coins
structure ReachedAnchorWalk {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}
    {A : NativeAnchorState D v O E} (good : D.Sound) (todo : List (Fin g)) where
  tape : NativeAnchorRun good p A todo
  Y : NativeAnchorState D v O E
  tr : Trace v
  hit : tape.Reaches Y tr
end BHPT.AtomPrep.FamilyAnchorState

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ τ u εb : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)
local notation "Chart" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Uncut" => (A.S.uncut_costed l0)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "r" => A.X.bound.radius
local notation "ρ" => G.jointFloor
local notation "α" => (pathAmp c)
local notation "Ink" => SColorScale.ink
local notation "Offer" => (A.offer c0 B T)
local notation "Extra" => (A.priorPairPortfolio s c0 stock cut fine B T prices l0 lv)
local notation "Mark" => (A.mark)
local notation "Tests" => (fun (_ : Fin N)=>[])
local notation "V" => (BulkSeed.withPathDegree (BulkSeed.withSpurParents (BulkSeed.withPathSlots (R:=A.R) Tests Mark) Mark) Mark)
local notation "Snapshot" => (A.priorSnapshot B T c0)
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option Elab.async false
variable (Q : A.Traced s c0 stock cut fine B T prices l0 lv (A.priorPairPortfolio s c0 stock cut fine B T prices l0 lv) allow excluded rates δ)
local notation "M" => Q.m
local notation "st" => (BulkGauge.state Paint (M).d (M).k (M).ω)
local notation "tags" => ((aux (A.priorPaint B T)).tags st (M).σ)
local notation "Bank" => ((M).namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
local notation "Seed" => (A.X.pathPriorSeed A.R Offer M Ink r (Seat).p (Seat).law (Seat).trials)
local notation "ground" => (A.X.scaffoldPalette.ground A.X.hub r)
local notation "supply" => (T.ink_supply A.Z.steps B.scale ground)
local notation "α0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)
local notation "rate" => (A.rate c0 cut s stock fine)
local notation "Geom" => (A.prior_geometry s l0 lv)
local notation "Dep" => ((Snapshot).bounded st (M).σ)
variable {L pair : Nat}
    (R : A.NativeRails (a:=a) (G:=G) L pair u τ εb) (P₀ : PriorTicks c a u δ ζ π τ)
    (d1 : δ≤1) (e1 : A.Z.loss≤1)
variable {q : List (List (Q.m.namedStock (show (A.offer c0 B T).mask=
    A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (paid : PinSample.Joint (Q.m.namedStock (show (A.offer c0 B T).mask=
    A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
local notation "Cap" => (thinLoad N L)
local notation "Alloc" => ((Bank).allocation paid)
local notation "Start" => (A.X.chargedAnchors Alloc r pair Cap)
local notation "prob" => (2*Chart^4/(N:Rat))
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Fit" => (A.prior_host_degree_fits s)
variable (a0 : 0<a) (τ0 : 0<τ) (ε0 : 0<ε)
local notation "Terms" => (A.fresh_degree_terms Fit c0 a0 prices lv R.degree)
local notation "T₀" => (BulkSeed.withSpurParents (BulkSeed.withPathSlots (R:=A.R) Tests Mark) Mark)
local notation "Small" => (prepRadius A.Z)
local notation "Charge" => (pathFreshScale c a)

local notation "State" => (NativeAnchorState A.S.D N (A.X.oldSlots Alloc) (A.X.oldEdges Alloc))
local notation "Walk" => (NativeAnchorRun A.S.sound prob Start (Start).cur.todo)
variable (more :
  let Z := A.X.chargedAnchors ((Q.m.namedStock (show (A.offer c0 B T).mask=
    A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).allocation paid)
      A.X.bound.radius pair (thinLoad (hostOrder n) L)
  (E : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat)) Z Z.cur.todo)→List E.Alarm)

set_option maxHeartbeats 5000000 in
set_option linter.unusedVariables false in
structure MasterFresh extends ReachedAnchorWalk (p:=prob) (A:=Start) A.S.sound (Start).cur.todo where
  rule : NativeAnchorRun.Consistent (D:=A.S.D) (p:=prob)
    (fun (Q : State)=>Q.ShortReady A.X.hub r pair Cap Cap)
    (fun (Q : State) (i : Fin g) (h : (Q.cur.A i).1<(A.S.D i).newOrder.length)
      (row : Q.cur.AnchorRow i h prob)=>row.tags=tags ∧
        row.charge=anchorCharge A.S.D i ((A.S.D i).current (Q.cur.A i).1 h)) tape
  live : (Y).ShortReady A.X.hub r pair Cap Cap
  retained : A.X.extendsOld Alloc (Y).cur.label
  painted : PaintedNew (aux (A.priorPaint B T)) st (M).σ Y
  strict : ∀ y,labelMultiplicity (Y).cur.S.charges y<(Y).cur.S.hostCap
  slot : ∀ i y,∀ o∈V y,BulkSeed.NewScore (((Seed).atSlot i y o).onOriginal A.S.D) tape Y tr A.S.D ε (pathScoreChart c a)
  edge : ∀ i y z,BulkSeed.NewScore (((Seed).atEdge i y z).onOriginal A.S.D) tape Y tr A.S.D ε (pathScoreChart c a)
  masked : ∀ i y z,BulkSeed.NewScore (((Seed).pathOrdinaryPair Mark i y z).onOriginal A.S.D) tape Y tr A.S.D ε (pathScoreChart c a)
  lower : ∀ (x : tape.Alarm),x∈tape.originalLowerMenu A.R Cut Uncut (Crop).recrop (Geom).2.2.2.1 (Geom).2.2.2.2 Small A.X.hub tags Dep
    (Start).cur.todo_balanced (Terms).lawful (Terms).rate τ0 R.newSource R.newGate→x.fail Y tr=false
  physical : ∀ (x : tape.Alarm),x∈(Seat).pathFreshObservedWithPairs ground Paint Ink st (M).σ tape (Start).cur.todo_balanced
    Cut Uncut (Crop).recrop supply G.joint_floor.1 α0 rate tags Dep Small (Geom).2.2.2.1 (Geom).2.2.2.2
      τ0 (Terms).lawful (Terms).rate R.newPair R.newTurn ε0 R.priced R.slot Mark Seed→x.fail Y tr=false
  degree : ∀ (x : tape.Alarm),x∈tape.nonhubMenu (Start).cur.todo_balanced Terms→x.fail Y tr=false
  passed : ∀ (x : tape.Alarm),x∈more tape→x.fail Y tr=false

include Q R paid in
set_option maxHeartbeats 2000000 in
theorem master_fresh (pair0 : 0<pair) (k2 : 2≤k) (dτ : δ≤τ) (pτ : π≤τ)
    (priceRoom : τ*Price.rowCap (pathChart c a)≤1/2)
    (addRoom : ∀ E,((more E).map Alarm.cost).sum≤1/8)
    (weighted : ∀ y,w*labelMultiplicity (A.X.initialCharges Alloc) y≤(8+loadMultiple (pathSamplerCost c))*N) :
    Nonempty (A.MasterFresh s c0 stock cut fine B T prices l0 lv allow excluded rates Q R paid a0 τ0 ε0 more) := by
  have width := A.native_fresh_errors prices R dτ pτ priceRoom
  have v2 : 2≤N := Nat.le_trans (by decide) R.hosts
  have widths := (BulkSeed.empty_path_observer_width (R:=A.R) (k:=k) Mark v2 k2).2
  have h0 : 0<Cap := Nat.succ_pos _
  obtain ⟨valid,charge,initial,finance⟩ := A.fresh_start c0 B T M paid pair L R.wpos R.Lpos R.Llog R.taxRich weighted
  let z : Fin N := ⟨0,Nat.succ_pos _⟩
  let menu := fun (E : NativeAnchorRun A.S.sound prob Start (Start).cur.todo)=>
    E.nonhubMenu (Start).cur.todo_balanced Terms++more E
  have room (E : NativeAnchorRun A.S.sound prob Start (Start).cur.todo) :
      ((menu E).map Alarm.cost).sum≤1/4 := by
    change (((E.nonhubMenu (Start).cur.todo_balanced Terms)++more E).map Alarm.cost).sum≤1/4
    rw [List.map_append,List.sum_append]
    exact Rat.le_trans (rat_add_le (Rat.le_of_lt (E.nonhub_menu_fee (Start).cur.todo_balanced Terms)) (addRoom E)) (by decide +kernel : (1:Rat)/16+1/8≤1/4)
  obtain ⟨E,Y,tr,hit,rule,fair,retained,painted,strict,slot,ordinary,masked,low,physical,pass⟩ :=
    A.select_fresh_with_peak s l0 c0 B T prices M Seat Tests Mark paid pair Cap Cap a0 Fit R.priced ε0 τ0 R.lcheap
      widths v2 (by omega) pair0 h0 charge valid initial finance R.degree width.1 width.2 z Writers (Q.heard z)
      rate R.slot R.newSource R.newGate R.newPair R.newTurn menu room
  exact ⟨⟨⟨E,Y,tr,hit⟩,rule,fair,retained,painted,strict,slot,ordinary,masked,low,physical,
    fun x h=>pass x (List.mem_append_left _ h),fun x h=>pass x (List.mem_append_right _ h)⟩⟩
end BHPT.AtomPrep.Parity.PathOpening
