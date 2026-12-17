module
public import BHPT.PathProgramPriorBoard
public import BHPT.PathProgramFreshInputs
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

theorem prior_board_scope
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
      (FrozenHubCopies.actualState (M.namedStock rfl)) M.σ δ e εb μ)
    (fresh : PaintedNew (aux (A.priorPaint B T)) (BulkGauge.state Paint M.d M.k M.ω) M.σ Y) :

  let G₀ := (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win)
  let S₀ := A.S.pathChanges A.C A.high A.ok clean G₀
  ScopedActivation (G₀.policyAt S₀ false) (G₀.policyAt S₀ true)
    G₀.status G₀.tape
    (A.R.table (Y.install A.S.sound (reach.length_done R₀).2).label
      (Y.install A.S.sound (reach.length_done R₀).2).slotOK
      (Y.install A.S.sound (reach.length_done R₀).2).edgeOK) := by
  intro G₀ S₀
  have proof := A.S.original_path_scope A.C A.high A.ok clean A.X (M.namedStock rfl) paid R₀ reach
    (fun _=>rfl) live.2.1 (Nat.le_of_eq live.2.2.2.2.1.symm) live.2.2.2.1 T A.Z.steps B.scale M.σ Cut Seat
    (fun x=>Nat.le_trans (A.incidence x) (Nat.le_max_left .. : D₀≤K₀))
    (fun x=>Nat.le_trans (A.frame.thin x) (Nat.le_max_right .. : prepMask w K N≤K₀))
    (amp c).1 (A.rate c0 cut s stock fine) A.incidence (prior_joint_small c0 prices) win
    (A.priorPaint B T).staticSlot (A.priorPaint B T).staticEdge A.priorBase
  exact proof fresh

theorem prior_board_registered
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
      (FrozenHubCopies.actualState (M.namedStock rfl)) M.σ δ e εb μ)
    :
    let G₀ := (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair hostCap slack R₀ reach live win)
    let S₀ := A.S.pathChanges A.C A.high A.ok clean G₀
    G₀.Earlier ∧ G₀.Current S₀ ∧ (∀ a,(G₀.cell a).Loose (S₀ a)) ∧
      ∀ a,G₀.bank.Active G₀.status G₀.tape ((G₀.policyAt S₀ true).menu a) := by
  intro G₀ S₀
  let Install := Y.install A.S.sound (reach.length_done R₀).2
  have rad : A.X.bound.radius≤Y.cur.S.radius := Nat.le_of_eq live.2.2.2.2.1.symm
  have home := live.2.2.2.1
  let safe := A.S.canonical_path_admissible_reached A.C A.high A.ok (R:=A.R) (Nat.succ_pos _)
    R₀ reach (fun _=>rfl) live.2.1 rad home
  let supply := fun L : SparsePalette N g=>T.ink_supply A.Z.steps B.scale (L.ground A.X.hub r)
  have cap x := Nat.le_trans (A.incidence x) (Nat.le_max_left .. : D₀≤K₀)
  have thin x := Nat.le_trans (A.frame.thin x) (Nat.le_max_right .. : prepMask w K N≤K₀)
  have curr := A.S.canonical_path_current A.C A.high A.ok Install clean Cut A.X.scaffoldPalette (Seat).law
    (Seat).trials G.joint_floor.1 (prior_joint_small c0 prices) supply cap thin
    (amp c).1 (A.rate c0 cut s stock fine) A.incidence safe (FrozenHubCopies.actualState (M.namedStock rfl))
    M.σ win
  have backup := A.S.canonical_path_backup A.C A.high A.ok Install clean Cut A.X.scaffoldPalette (Seat).law
    (Seat).trials G.joint_floor.1 (prior_joint_small c0 prices) supply cap thin
    (amp c).1 (A.rate c0 cut s stock fine) A.incidence safe (FrozenHubCopies.actualState (M.namedStock rfl))
    M.σ win
  exact ⟨rfl,curr,A.S.pathChanges_loose A.C A.high A.ok clean G₀,backup⟩

end BHPT.AtomPrep.Parity.PathOpening
