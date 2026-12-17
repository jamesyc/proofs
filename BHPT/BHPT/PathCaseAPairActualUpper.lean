module
public import BHPT.PathCaseAPairP1Reference
public import BHPT.PathCaseAPairArrival
public import BHPT.PathCaseAPairHeadroom

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {limit : Fin g→Nat} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {N : NativeBank v g} {C : PColorScale} (T : PColorTargets N C)
    (n : Nat) (scale : N.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (B : BulkBoard R v 5) (M : B.Changes)
    (paint : B.paint=T.bulkPaint n scale) (ink : B.ink=SColorScale.ink)
    {p : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E} {W : List (Fin g)}
local notation "mark" => (fun a x=>SpurChain.marked (M a) x)

include paint ink in
theorem path_actual_pair_upper (v0 : 0<v) (e : Rat)
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (ordinary : ∀ i y z,(B.ordinaryInner M i y z).Banked e)
    (parents : ∀ i z,(B.census i z (B.spurParents M) (B.spur_parents_coeffs M)).Banked e)
    (crop : D.Recrop U) (run : NativeAnchorRun good p A W) {tr : Trace v} (reach : run.Reaches Z tr)
    (label : B.label=Z.cur.label)
    {ρ c : Rat} (supply : InkSupply B.paint B.ink B.ground ρ) (ρ0 : 0<ρ) (c0 : 0≤c)
    (cap : ∀ i y z,B.readSeat.pathPairInterior mark i y z≤c*(v:Rat))
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (same : B.status=BulkGauge.state B.paint d k ω) (δ ε : Rat) (ε0 : 0≤ε)
    (read : ∀ L∈PathInteriorProbe.menu B.ground B.paint B.ink B.readSeat mark supply ρ0 c0 v0 cap,
      L.Read B.paint d k ω B.tape δ ε)
    (f : Edge v) (η τ clip : Rat) (η0 : 0≤η)
    (mean : f.low∉B.ground.banned (.inl f.high) →
      (v:Rat)*B.pathArrivalMean run f tr-B.before.pairTarget f≤(v:Rat)^2*η-(v:Rat)*τ)
    (noise : B.pathArrivalNoise run f tr≤τ)
    (ideal : ((List.finRange g).map fun i=>B.readSeat.pathPairInterior mark i f.low f.high).sum+
      B.before.pairTarget f≤(v:Rat)^2*(T.remainder f.low f.high-C.path)+clip)
    (comp : (v:Rat)^2*(3*δ+(g:Rat)*(2*PathInteriorProbe.amplitude v c ρ)*ε)+
      (v:Rat)^2*η+clip≤(v:Rat)^2*((C.slack/2)*(T.remainder f.low f.high-C.path+C.slack)))
    (fees : B.pathReportError M e f≤(v:Rat)^2*(C.slack/2)) :
    B.wholeAt M f≤1 := by
  have inside := B.path_native_report_read M f v0 supply ρ0 c0 cap d k ω same δ ε ε0 read
  have arr := B.path_arrival_from_original crop cost run reach label f η0 mean noise
  unfold BulkBoard.pathReportMeasure at *
  apply path_spend_physical_headroom T n scale B M paint ink f v0 e live loose early cost within ordinary parents _ fees
  dsimp only
  unfold BulkBoard.pathReportMeasure
  grind

end BHPT.AtomPrep.PinMerge
