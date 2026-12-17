module
public import BHPT.TerminalPhysicalIdeal

@[expose] public section

/-! Discharge the leading physical-edge bill from the joint *signed* primary
arrival comparison. Masks, paint, initial pins and the reached anchors belong
to the original experiment throughout this reduction. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun TipBook.Tape
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

theorem edge_price_limit (st : BulkStatus v g) (σ : BulkTape v g 5) (f : Edge v) :
    let price := edgeFactor (T.colors.bulkPaint t scale protect) st σ
      SColorScale.ink.ordinaryEdge f.low f.high
    0 ≤ price ∧ price ≤ C.jointFloor⁻¹ := by
  dsimp only
  rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,f.canonical_low_high]
  apply rawFactor_price _ _ C.joint_floor.1
  rw [T.colors.exact_color_density,T.colors.physical_colors]
  change C.jointFloor≤(C.stock-C.leaf+C.ε)*T.colors.ideal f.low f.high
  have p := Rat.mul_le_mul_of_nonneg_left (T.colors.ideal_floor f.low f.high) (Rat.le_of_lt C.ε0)
  have q := Rat.mul_le_mul_of_nonneg_right (show C.ε≤C.stock-C.leaf+C.ε by have t := C.leaf_le; grind)
    (Rat.le_trans (Rat.le_of_lt C.δ0) (T.colors.ideal_floor f.low f.high))
  exact Rat.le_trans (Rat.le_trans C.joint_floor.2.1 p) q

private theorem unscale {u e : Rat} (u0 : 0<u) {A B : Fin g → Rat}
    (ineq : ((List.finRange g).map fun i=>A i/u).sum ≤
      ((List.finRange g).map fun i=>B i/u).sum + e) :
    ((List.finRange g).map A).sum ≤ ((List.finRange g).map B).sum + u*e := by
  have eq (X : Fin g→Rat) : u*((List.finRange g).map fun i=>X i/u).sum =
      ((List.finRange g).map X).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt u0)]
  have h := Rat.mul_le_mul_of_nonneg_left ineq (Rat.le_of_lt u0)
  rwa [Rat.mul_add,eq,eq] at h

private theorem signed_bill {mass ideal arr plan v loss clip target floor price η allowance : Rat}
    (raw : mass≤ideal+loss) (base : ideal+plan≤target+clip)
    (pair : v*arr-plan≤η) (room : loss+clip+η ≤ floor*allowance)
    (positive : 0<floor) (a0 : 0≤allowance) (pay : 0≤price ∧ price≤floor⁻¹) :
    price*(mass+v*arr-target) ≤ allowance := by
  have p := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans
    (show mass+v*arr-target ≤ loss+clip+η by grind) room) pay.1
  have q := Rat.mul_le_mul_of_nonneg_right pay.2
    (Rat.mul_nonneg (Rat.le_of_lt positive) a0)
  exact Rat.le_trans p (Rat.le_trans q (by
    rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt positive),Rat.one_mul]
    exact Rat.le_refl))

variable (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    {L : Fin g→Nat} (cost : D.Costed w v L) (D₀ b : Nat)
    (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.colors.bulkPaint t scale protect) keep)→Bool)
    (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω) σ δ e ε μ)
    (within : ∀ i,(F i).order≤v)
    (reg : let paint := T.colors.bulkPaint t scale protect
      ∀ Z∈InteriorProbe.menu (X.scaffoldPalette.ground X.hub r) paint SColorScale.ink
        J.seat good within (T.colors.ink_supply t scale protect _) C.joint_floor.1 J.v0,
        Z.Read paint d keep ω σ δ e)
    (e0 : 0≤e)
    (η : Rat)
    (room : (v:Rat)^2*(3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat C.jointFloor)*e)+
      12*J.M*(v:Rat)*((J.a*D₀:Nat):Rat) + (v:Rat)^2*η ≤
        C.jointFloor*((v:Rat)^2*(C.ε/2)))

include reg e0 room in
theorem signed_physical_of_pair :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    ∀ f : Edge v,
      (v:Rat)*(H.arrivalMeasure f.low f.high+H.arrivalMeasure f.high f.low)-H.pairPlan f
        ≤ (v:Rat)^2*η →
      edgeFactor H.paint st σ H.ink.ordinaryEdge f.low f.high*
        (H.physicalMeasure f-2*(normalCount (J:=J) R:Rat)*T.colors.ideal f.low f.high)
          ≤(v:Rat)^2*(C.ε/2) := by
  intro st H f pair
  have seat : H.before=J.seat := native_before_interior T t scale protect r run reach empty gfar
    home rad cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  have raw := native_interior_read T t scale protect r run reach empty gfar home rad cost D₀ b α
    α1 rate cap thin d keep ω σ δ e ε μ win good within f reg e0
  have base := T.native_ideal_cap H seat cost within (fun x=>cap (.inl x)) f
  have v0 := Rat.natCast_pos.mpr J.v0
  have sq : 0<(v:Rat)^2 := by
    rw [Rat.pow_succ,Rat.pow_one]
    exact Rat.mul_pos v0 v0
  have h := unscale (A:=fun i=>H.interiorMeasure i f.low f.high)
    (B:=fun i=>J.seat.interiorLoad i f.low f.high) sq raw
  exact signed_bill h base pair room C.joint_floor.1
    (Rat.mul_nonneg (Rat.le_of_lt sq) (Rat.mul_nonneg (Rat.le_of_lt C.ε0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))))
    (edge_price_limit T t scale protect st σ f)

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition
variable {v g K c : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W)

noncomputable def pairTarget (f : Edge v) : Rat :=
  ((List.finRange D.jobs.length).map fun a =>
    if 0<(D.job a).2.fixed.length then BulkBoard.joint (S.law a) f.low f.high else 0).sum

theorem pairTarget_agrees (H : BulkBoard R v c) (seat : H.before=S) (f : Edge v) :
    S.pairTarget f=H.pairPlan f := by
  rw [←seat,pairTarget,BulkBoard.pairPlan,H.ideal_fare,H.ideal_fare,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change (if 0<(H.job a).fixed then BulkBoard.joint (H.cell a).source f.low f.high else 0)=_
  unfold BulkBoard.joint
  split <;> grind

/-- Weighted old placement plus the exact, path-dependent conditional mean of
all later placements. The tests below use no cell from the post-run board. -/
noncomputable def pairCompensator (f : Edge v) (tr : Trace v) : Rat :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low
  (A.cur.realizedFare a f.high+A.cur.realizedFare b f.low)+
    (fareMean a f.high N tr+fareMean b f.low N tr)

noncomputable def pairNoise (f : Edge v) (tr : Trace v) : Rat :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low
  rawResidual (twoHostValue f.high f.low (nextFare a) (nextFare b)) N tr

end BHPT.AtomPrep.PinMerge.SeatPlan
