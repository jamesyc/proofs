module
public import BHPT.PathProgramPriorTuples
public import BHPT.PathCaseAOriginalSeed
public import BHPT.PathCaseAOriginalReached

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "D₀" => (2*hubQuota w K N)
local notation "K₀" => (max D₀ (prepMask w K N))
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "clean" => (A.S.expand_clean A.C A.high A.ok)
set_option quotPrecheck false
noncomputable def priorBoard
    (M : BulkSelection (A.offer c0 B T))
    {q : List (List (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (paid : PinSample.Joint (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
    (pair hostCap slack : Nat)
    {p : Rat}
    (R₀ : NativeAnchorRun A.S.sound p
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (fun i=>A.X.occupied i++((M.namedStock rfl).allocation paid).paidSites i)
      (A.X.skeletonEdges++((M.namedStock rfl).allocation paid).physicalEdges)} 
    {tr : Trace (hostOrder n)} (reach : R₀.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair hostCap slack)
    {δ e εb μ : Rat}
    (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
      (FrozenHubCopies.actualState (M.namedStock rfl)) M.σ δ e εb μ) : BulkBoard A.R N 5 :=
  A.S.original_path_board A.C A.high A.ok clean A.X (M.namedStock rfl) paid R₀ reach (fun _=>rfl)
    live.2.1 (Nat.le_of_eq live.2.2.2.2.1.symm) live.2.2.2.1
    T A.Z.steps B.scale M.σ Cut Seat
    (fun x=>Nat.le_trans (A.incidence x) (Nat.le_max_left .. : D₀≤K₀))
    (fun x=>Nat.le_trans (A.frame.thin x) (Nat.le_max_right .. : prepMask w K N≤K₀))
    (amp c).1 (A.rate c0 cut s stock fine) A.incidence (prior_joint_small c0 prices) win

theorem prior_board_seed
    (M : BulkSelection (A.offer c0 B T))
    {q : List (List (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (paid : PinSample.Joint (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
    (pair hostCap slack : Nat)
    {p : Rat}
    (R₀ : NativeAnchorRun A.S.sound p
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (fun i=>A.X.occupied i++((M.namedStock rfl).allocation paid).paidSites i)
      (A.X.skeletonEdges++((M.namedStock rfl).allocation paid).physicalEdges)} 
    {tr : Trace (hostOrder n)} (reach : R₀.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair hostCap slack)
    {δ e εb μ : Rat}
    (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
      (FrozenHubCopies.actualState (M.namedStock rfl)) M.σ δ e εb μ) :
    (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win).seed=A.X.pathPriorSeed A.R (A.offer c0 B T) M SColorScale.ink r
      (Seat).p (Seat).law (Seat).trials := by
  have first := A.S.original_path_seed A.C A.high A.ok clean A.X
    (M.namedStock rfl) paid R₀ reach (fun _=>rfl) live.2.1
    (Nat.le_of_eq live.2.2.2.2.1.symm) live.2.2.2.1 T A.Z.steps B.scale M.σ Cut Seat
    (fun x=>Nat.le_trans (A.incidence x) (Nat.le_max_left .. : D₀≤K₀))
    (fun x=>Nat.le_trans (A.frame.thin x) (Nat.le_max_right .. : prepMask w K N≤K₀))
    (amp c).1 (A.rate c0 cut s stock fine) A.incidence (prior_joint_small c0 prices) win
  exact first.trans (congrArg (fun st=>(⟨Paint,SColorScale.ink,st,M.σ,A.X.hub,r,A.X.scaffoldPalette,
    (Seat).p,(Seat).law,(Seat).trials⟩ : BulkSeed A.R N 5)) (M.path_named_state rfl))

theorem prior_board_ids
    (M : BulkSelection (A.offer c0 B T))
    {q : List (List (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (paid : PinSample.Joint (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
    (pair hostCap slack : Nat)
    {p : Rat}
    (R₀ : NativeAnchorRun A.S.sound p
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair hostCap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (fun i=>A.X.occupied i++((M.namedStock rfl).allocation paid).paidSites i)
      (A.X.skeletonEdges++((M.namedStock rfl).allocation paid).physicalEdges)} 
    {tr : Trace (hostOrder n)} (reach : R₀.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair hostCap slack)
    {δ e εb μ : Rat}
    (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
      (FrozenHubCopies.actualState (M.namedStock rfl)) M.σ δ e εb μ) :
    (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win).status=BulkGauge.state Paint M.d M.k M.ω ∧ (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win).tape=M.σ ∧ (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win).label=Y.cur.label :=
  ⟨M.path_named_state _,rfl,rfl⟩

end BHPT.AtomPrep.Parity.PathOpening
