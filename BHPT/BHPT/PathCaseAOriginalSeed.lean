module
public import BHPT.PathCaseAOriginalBoard
public import BHPT.PathCaseACanonicalSeed

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge PinColor AtomDecomposition.Expansion PathCase FamilyAnchorState NativeAnchorRun
variable {g K w l b d m r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
    (X : S.D.Scaffold (hostOrder b))
    {H : List (HubPlacement (hostOrder b) g)} {Mask : HubPlacement (hostOrder b) g→Fin (hostOrder b)→Bool}
    (bank : FrozenHubCopies H Mask) {L : List (List bank.Copy)}
    (paid : PinSample.Joint bank.stock L)

variable {A Z : NativeAnchorState S.D (hostOrder b)
      (fun i=>X.occupied i++(bank.allocation paid).paidSites i)
      (X.skeletonEdges++(bank.allocation paid).physicalEdges)}
    {W₀ : List (Fin g)} {p : Rat} {good : S.D.Sound}
    (run : NativeAnchorRun good p A W₀) {tr : Trace (hostOrder b)} (reach : run.Reaches Z tr)
    (empty : ∀ i,(A.cur.A i).1=0) (gfar : Z.cur.GuestFar) (rad : r≤Z.cur.S.radius)
    (home : Z.cur.S.fixedHubs=X.hub)
variable {G : PColorScale} (T : PColorTargets bank.bank G) (n : Nat)
    (scale : bank.bank.scale=inflationPair G.physicalKeep G.slotKeep G.ζ)
    (σ : BulkTape (hostOrder b) g 5)
    {α δ e ε μ : Rat} {limit : Fin g→Nat} {N : Nat}
    (cost : (S.trim C high ok).body.Costed w N limit)
    (seat : SeatPlan R (hostOrder b))
    (hcap : ∀ x,(rosterIncidence X.hub x).length≤d)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤d)
    (α1 : 1≤α) (rate : (hostOrder b:Rat)*seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤m)

private theorem original_order_pos (b : Nat) : 0<hostOrder b := by unfold hostOrder; omega
local notation "V0" => (original_order_pos b)
local notation "Supply" => (fun L : SparsePalette (hostOrder b) g=>T.ink_supply n scale (L.ground X.hub r))
local notation "I" => (Z.install good (And.right (reach.length_done run)))
local notation "Guards" => (S.canonical_path_admissible_reached C high ok V0 run reach empty gfar rad home)

variable (ρ1 : G.jointFloor≤1)
    (win : BulkWindow (pathCatalogue
      (S.canonical_path_lines C high ok clean (original_order_pos b) X.scaffoldPalette seat.law seat.trials
        G.joint_floor.1 (fun L : SparsePalette (hostOrder b) g=>T.ink_supply n scale (L.ground X.hub r)) hcap thin)
        α1 rate cap G.joint_floor.1 ρ1) bank.actualState σ δ e ε μ)

local notation "Board" => (S.original_path_board C high ok clean X bank paid run reach empty gfar rad home T n scale σ
  cost seat hcap thin α1 rate cap ρ1 win)


theorem original_path_seed :
    (Board).seed =
      (⟨T.bulkPaint n scale,SColorScale.ink,bank.actualState,σ,X.hub,r,X.scaffoldPalette,seat.p,
        seat.law,seat.trials⟩ : BulkSeed R (hostOrder b) 5) :=
  S.canonical_path_seed C high ok I clean cost X.scaffoldPalette seat.law seat.trials G.joint_floor.1 ρ1
    Supply hcap thin α1 rate cap Guards bank.actualState σ win

end BHPT.AtomPrep.Parity.Program

namespace BHPT.AtomPrep.PinMerge.BulkSelection
open Coins Nibble PinColor
variable {v g c : Nat} {P : BulkPaint v g c} {H : List (HubPlacement v g)}
    {A : BulkHubOffer P H} (M : BulkSelection A)
    {mask : HubPlacement v g→Fin v→Bool} (same : A.mask=mask)

/-- Retagging the actual selected bank does not change any physical bit. -/
theorem path_named_state : (M.namedStock same).actualState=BulkGauge.state P M.d M.k M.ω := rfl

end BHPT.AtomPrep.PinMerge.BulkSelection
