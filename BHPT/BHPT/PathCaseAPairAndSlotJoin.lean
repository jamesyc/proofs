module
public import BHPT.PathCaseAPairFeeBound
public import BHPT.PathCaseAMarkedSlotPressure
public import BHPT.PathCaseAHostLedger

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun
variable {v g K w : Nat} {F : Family g} {U : AtomDecomposition F K}
    {D : U.Trim} {R : D.body.Expansion} {limit : Fin g→Nat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {N : NativeBank v g} {C : PColorScale} (T : PColorTargets N C)
    (n : Nat) (scale : N.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (B : BulkBoard R v 5) (M : B.Changes)
    (paint : B.paint=T.bulkPaint n scale) (ink : B.ink=SColorScale.ink)
    {p : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E} {W : List (Fin g)}
local notation "mark" => (fun a x=>SpurChain.marked (M a) x)

include paint ink in
/-- One paid report ledger supplies the whole marked occupancy and both
orientations of the same actual physical pressure. Charges are uniform
over all sites and edges, not a separate choice of paid certificate. -/
theorem path_pair_slot_pressure
    (v0 : 0<v) (e : Rat) (e0 : 0≤e)
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.body.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (targets : T.ordinary=B.readSeat.pathIdealDensity mark)
    (banked : ∀ i kind,(B.pathReport M i kind).Banked e)
    {q h : Rat} (q0 : 0≤q)
    (census : ∀ i y,B.debit (B.census i y _ B.plain_coeffs) e≤(v:Rat)*q)
    (slotRoom : q+6*B.pathRoleError≤C.κ/20)
    (rows : g≤2*v)
    (host : ∀ y,B.hostDebt y≤(v:Rat)*h)
    (fee : 4*((doubleFactor B.amp B.floor+B.floor⁻¹*B.floor⁻¹)*q+6*B.pathEdgeRoleFee)+2*h≤C.slack/2)
    (crop : D.body.Recrop U) (run : NativeAnchorRun good p A W) {tr : Trace v} (reach : run.Reaches Z tr)
    (label : B.label=Z.cur.label)
    {ρ c : Rat} (supply : InkSupply B.paint B.ink B.ground ρ) (ρ0 : 0<ρ) (c0 : 0≤c)
    (cap : ∀ i y z,B.readSeat.pathPairInterior mark i y z≤c*(v:Rat))
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (same : B.status=BulkGauge.state B.paint d k ω) (δ ε : Rat) (ε0 : 0≤ε)
    (read : ∀ L∈PathInteriorProbe.menu B.ground B.paint B.ink B.readSeat mark supply ρ0 c0 v0 cap,
      L.Read B.paint d k ω B.tape δ ε)
    (η τ clip : Rat) (η0 : 0≤η)
    (mean : ∀ f : Edge v,f.low∉B.ground.banned (.inl f.high) →
      (v:Rat)*B.pathArrivalMean run f tr-B.before.pairTarget f≤(v:Rat)^2*η-(v:Rat)*τ)
    (noise : ∀ f,B.pathArrivalNoise run f tr≤τ)
    (ideal : ∀ f : Edge v,((List.finRange g).map fun i=>B.readSeat.pathPairInterior mark i f.low f.high).sum+
      B.before.pairTarget f≤(v:Rat)^2*(T.remainder f.low f.high-C.path)+clip)
    (comp : ∀ f : Edge v,(v:Rat)^2*(3*δ+(g:Rat)*(2*PathInteriorProbe.amplitude v c ρ)*ε)+
      (v:Rat)^2*η+clip≤(v:Rat)^2*((C.slack/2)*(T.remainder f.low f.high-C.path+C.slack))) :
    (∀ i y,B.occupation M i y≤1) ∧ ∀ f,B.wholeAt M f≤1 := by
  constructor
  · intro i y
    apply path_marked_occupation T n scale B M paint ink live loose early cost v0
      B.readSeat rfl (fun _=>rfl) mark (fun _ _=>rfl) targets i y (within i) e (banked i (.occupation y))
    rw [B.path_census_debit_same]
    have m := B.path_width_le cost i (within i)
    have h := Rat.mul_le_mul_of_nonneg_left m (Rat.mul_nonneg (by decide : (0:Rat)≤2) B.window.err0)
    change 2*B.pathRoleError*B.pathSlotWidth i≤2*B.pathRoleError*(3*(v:Rat)) at h
    have qcap := rat_add_le (census i y) h
    have e : (v:Rat)*q+(2*B.pathRoleError)*(3*(v:Rat))=(v:Rat)*(q+6*B.pathRoleError) := by
      rw [Rat.mul_add]
      congr 1
      let f := B.pathRoleError
      change 2*f*(3*(v:Rat))=(v:Rat)*(6*f)
      calc
        2*f*(3*(v:Rat)) = (2*3)*((v:Rat)*f) := by
          rw [Rat.mul_assoc 2,←Rat.mul_assoc f 3,Rat.mul_comm f 3,
            Rat.mul_assoc 3,Rat.mul_comm f (v:Rat),←Rat.mul_assoc 2]
        _ = (v:Rat)*(6*f) := by
          rw [show (2:Rat)*3=6 by decide +kernel,←Rat.mul_assoc 6,
            Rat.mul_comm 6 (v:Rat),Rat.mul_assoc (v:Rat)]
    rw [e] at qcap
    exact Rat.le_trans qcap (Rat.mul_le_mul_of_nonneg_left slotRoom Rat.natCast_nonneg)
  · intro f
    have fees := B.path_aggregate_paired_fee M cost within rows e0 q0 census
      (fun i y=>by rw [B.path_census_debit_same];exact census i y) host fee f
    exact path_actual_pair_upper T n scale B M paint ink v0 e live loose early cost within
      (fun i y z=>banked i (.interior y z)) (fun i z=>banked i (.parent z))
      crop run reach label supply ρ0 c0 cap d k ω same δ ε ε0 read f η τ clip η0
      (mean f) (noise f) (ideal f) (comp f) fees

end BHPT.AtomPrep.PinMerge.BulkBoard
