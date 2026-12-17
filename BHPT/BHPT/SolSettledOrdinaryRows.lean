module
public import BHPT.SolNativeOrdinaryPay

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary TerminalMoments
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.colors.bulkPaint t scale protect) keep)→Bool)
    (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω) σ δ e ε μ)

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "st" => BulkGauge.state paint d keep ω
local notation "G" => provisionalPressureBoard T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win
local notation "S" => settledProgram T t scale protect r run reach empty gfar home rad false
local notation "suite" => settledMarkedWatches T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep
private abbrev diagonal (y z : Fin v) := TipBook.protectedSurvey (D:=D) keep y z (fun _=>1)
  (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ

set_option maxHeartbeats 2500000 in
/-- Read every actual marked ordinary row from one installed payment
and the same signed census bank. No representative or average
parent positions replace the realized witness columns. -/
theorem settled_all_marked_ordinary
    {η err τ pay : Rat} (Q : PaidOrdinaryAtoms (settledTable (R:=R) run reach))
    (s lo : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (w0 : 0<w) (err0 : 0≤err) (τ0 : 0<τ) (guests : g≤2*v)
    (seen : ∀ V∈J.ordinaryWitnessSheet T.colors t scale protect,
      GoodRead (allNativePorts v g) (paint).keepRate δ keep (V.outer paint) ∧
      GoodRead (planAddresses (bulkPlanSize paint keep) t) (planProb s) δ ω (V.middle paint d keep) ∧
      GoodRead (colorTapeAddresses (paint).stock (allNativePorts v g)) (colorTapeProb (paint).stock) δ σ
        (V.late paint d keep ω))
    (ad : ∀ a,((S).menu a).LocalAdmitted st σ)
    (matched : ∀ W∈suite,Box (W.cost Q.choices-W.mean ((S).live st σ) ((S).normalized st σ)) (η*(v:Rat)))
    (bank : ∀ i y (f : (G).Field Rat),∀ ok : (G).coefficients f,
      f∈nativeMarkedCensus (C:=C) (J:=J) keep y→((G).census i y f ok).Banked err)
    (cap₀ : Nat) (captured : U.SmallCapture (G).radius cap₀ (G).label)
    (room : 6*BulkReport.error G+2*(G).floor⁻¹*err+2*Survey.singletonSurcharge G/(w:Rat)+
      Survey.singletonTicket G*((2*cap₀:Nat):Rat)/((v:Rat)*(v:Rat))≤pay)
    (large : TipBook.markedClipCutoff X.bound.fixedDegree (G).reach X.columnCap (C.κ/20) τ≤v) :
    ∀ y z (away : z≠y),
      let V := diagonal (C:=C) (D:=D) keep y z
      let W := J.ordinaryWitnessColumn T.colors t scale protect y z away
      Box (J.route.matched R (settledInstalled run reach) Q V.q-J.atomGoal V.f)
        ((η+(3*δ+(W.activeCount keep:Rat)*(W.cap*e))+τ+pay)*(v:Rat)) := by
  intro y z away V W
  apply settled_ordinary_marked_row T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win Q y z away
    s lo s0 s1 lo0 low e0 gain w0 err0 τ0 guests seen ad _ _ cap₀ captured room large
  · apply matched
    exact settled_marked_watch_mem T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep y z away
  · intro i
    exact bank i y _ _
      (native_marked_census_mem T t scale protect r run reach empty gfar home rad
        cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep y z away)

end BHPT.AtomPrep.AtomDecomposition.Expansion
