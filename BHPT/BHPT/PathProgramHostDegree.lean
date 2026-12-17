module
public import BHPT.PathProgramPriorVariance
public import BHPT.PathCaseAOldHostPaid

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun PinSample
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Offer" => (A.offer c0 B T)
local notation "Wprice" => (pathSamplerPrice w K c b N a)

include s in
theorem prior_host_degree_fits : Fits n A.deck.batch.family := by
  constructor
  · intro i
    have d := (A.deck.batch.rows i).edges
    have q := s.bounded i
    change (A.deck.batch.rows i).body.size≤n
    omega
  · have h := A.deck.batch.budget
    rw [s.full] at h
    omega

noncomputable def priorHostDegreeColumns : List (BulkColumn N g 5) :=
  A.S.pathDegreeColumns A.X (A.prior_host_degree_fits s) rfl Offer D₀ A.frame.low D₀ A.incidence
    SColorScale.ink.ordinaryEdge

theorem prior_host_degree_enrollment (a0 : 0<a) :
    (A.priorHostDegreeColumns s c0 B T).length=N ∧
      ∀ y∈A.priorHostDegreeColumns s c0 B T,y.arity+1≤Wprice ∧ y.Calibrated Wprice ∧
        y.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have p := (A.sampler_width c0 a0 b).1
  have w : D₀+2≤Wprice := by have g := p.wo;omega
  have z := Nat.le_trans (Nat.mul_le_mul_left (2*(D₀+1)) (show D₀≤24*D₀ by omega)) p.bill
  have Q := A.S.path_degree_columns_eligible A.X (A.prior_host_degree_fits s) rfl
    Offer D₀ A.frame.low D₀ A.incidence SColorScale.ink.ordinaryEdge
    Wprice Wprice (prepRadius A.Z) s.upper z w
  exact ⟨Q.1,fun y m=>⟨Q.2.2.2 y m,Q.2.1 y m,Q.2.2.1 y m⟩⟩

def oldFullDegreeCap (c : Nat) : Nat := natCeil (4+16*primaryMax c)

include c0 in
theorem old_full_degree_cap_pos : 0<oldFullDegreeCap c := by
  have q := (primary_floor_ranges c0).2.2.2.2.2.2
  have k : 0≤4+16*primaryMax c := by grind only
  have d := (natCeil_between (4+16*primaryMax c) k).1
  apply Nat.pos_of_ne_zero
  intro h
  unfold oldFullDegreeCap at h
  rw [h,Rat.natCast_ofNat] at d
  grind only

variable (prices : PathPrices U n a ζ G) (M : BulkSelection (A.offer c0 B T)) {δ : Rat}
    (δ1 : δ≤1) (loss1 : A.Z.loss≤1)
    (read : ∀ y∈A.priorHostDegreeColumns s c0 B T,y.Read
      (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω M.σ δ A.Z.loss)
    (logs : 16≤(hostOrder n).log2)

set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))

include read δ1 loss1 prices in
theorem prior_host_degree_drift :
    ∀ y,(Bank).fixedDrift (A.S.pathDegreePins A.X) y≤(oldFullDegreeCap c:Rat)*(N:Rat) := by
  have hm := (primary_floor_ranges c0).2.2.2.2.2.2
  have e : (Paint).bank.scale*(Offer).upper≤8*primaryMax c := by
    change B.bank.scale*primaryMax c≤_
    rw [B.scale]
    exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (Rat.le_trans (by decide) hm)
  have q : 0≤4+16*primaryMax c := by grind only
  have k := (natCeil_between (4+16*primaryMax c) q).1
  have p : 3+2*((Paint).bank.scale*(Offer).upper)≤(oldFullDegreeCap c:Rat) := by
    unfold oldFullDegreeCap
    grind only
  exact A.S.path_degree_drift_from_tape A.X (A.prior_host_degree_fits s) rfl Offer D₀ A.frame.low
    D₀ A.incidence SColorScale.ink.ordinaryEdge M rfl A.Z.loss_pos loss1 δ1 p read

noncomputable def priorHostDegreeAlarms : List (PinSample.Alarm (Bank).stock) :=
  A.S.pathOldHostDegreeAlarms A.X (Bank) logs A.frame.sc (old_full_degree_cap_pos c0)
    (A.prior_host_degree_drift s c0 B T prices M δ1 loss1 read)

theorem prior_host_degree_alarms_room :
    ((A.priorHostDegreeAlarms s c0 B T prices M δ1 loss1 read logs).map PinSample.Alarm.cost).sum≤1/8 :=
  Rat.le_of_lt (A.S.path_old_host_degree_alarms_fee A.X (Bank) logs A.frame.sc
    (old_full_degree_cap_pos c0) (A.prior_host_degree_drift s c0 B T prices M δ1 loss1 read))

theorem prior_host_degree_alarms_paid (w0 : 0<w) (k0 : 0<K)
    {q : List (List (Bank).Copy)} (paid : Joint (Bank).stock q)
    {O : Fin g→List (Fin N)} {E : List (Edge N)} (start : NativeAnchorState A.S.D N O E)
    (zero : ∀ i,(start.cur.A i).1=0) (keeps : A.X.extendsOld ((Bank).allocation paid) start.cur.label)
    (pass : ∀ x∈A.priorHostDegreeAlarms s c0 B T prices M δ1 loss1 read logs,x.signal q=false) :
    ∀ y,start.cur.measuredWeight (nonhubDegrees A.S.D) [y]≤(8+loadMultiple (oldFullDegreeCap c))*N := by
  exact A.S.path_old_host_degree_alarms_paid A.X (Bank) paid start zero keeps logs A.frame.sc
    (old_full_degree_cap_pos c0) (A.prior_host_degree_drift s c0 B T prices M δ1 loss1 read)
    (A.S.path_old_degree_skeleton A.X k0 w0 (Nat.succ_pos _) A.frame.weights) pass

end BHPT.AtomPrep.Parity.PathOpening
