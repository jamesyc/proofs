module
public import BHPT.PhysicalMarkedPin
public import BHPT.TerminalOrdinaryPreDraw
public import BHPT.TerminalOrdinarySettled
public import BHPT.SolNativeOrdinaryPay

@[expose] public section

/-! Register the ordinary incidence paint weights with the same stage as the
pin rows. The amplitudes use the guest degree sum, not the atom size. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)


variable {L : Fin g→Nat} (cost : D.Costed w v L)
local notation "Paint" => T.colors.bulkPaint t scale protect
local notation "price" => (3*α/C.jointFloor/(v:Rat))
local notation "ink" => SColorScale.ink.ordinarySlot

include α1 in
theorem degree_quote_pos (J : TipBook R X n) (C : SColorScale) :
    0≤3*α/C.jointFloor/(v:Rat) := by
  exact Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_trans (by decide) α1))
    (Rat.le_of_lt (Rat.inv_pos.mpr C.joint_floor.1)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))

theorem ordinary_slot_supply (i : Fin g) (y : Fin v) :
    C.jointFloor≤(Paint).density (guestSlotPort i y,ink) := by
  rw [T.colors.exact_color_density,T.colors.slot_colors]
  change C.jointFloor≤T.colors.ordinary i y+C.κ/20
  have a := C.joint_floor.2.2.1
  have i := T.colors.ordinary_nonneg i y
  grind only

include cost α1 rate in
theorem ordinary_degree_cap (y : Fin v) (i : Fin g) :
    Box (J.seat.degreeCoefficient Paint ink X.scaffoldPalette X.hub r y i) price := by
  have room : (F i).order≤v := by have t := J.order;have h := J.size i;omega
  apply J.seat.degree_coefficient_cap cost i room Paint ink X.scaffoldPalette X.hub r y α
    (Rat.le_trans (by decide) α1) _ C.jointFloor C.joint_floor.1
    (ordinary_slot_supply T t scale protect i y)
  intro a path
  have hp := (J.seat.trials a).point path y
  unfold EdgeLaw.onHost at hp
  have b := Rat.mul_le_mul_of_nonneg_right hp (Rat.natCast_nonneg (a:=v))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0)),Rat.mul_comm] at b
  exact Rat.le_trans b rate

local notation "pr0" => degree_quote_pos α α1 J C
local notation "bound" => ordinary_degree_cap T t scale protect r α α1 rate cost
noncomputable def ordinaryDegreeRows :=
  J.seat.degreeMenu Paint ink X.scaffoldPalette X.hub r price pr0 bound

local notation "Rows" => ordinaryDegreeRows T t scale protect r α α1 rate cost

theorem ordinary_degree_bill (J : TipBook R X n) (C : SColorScale) :
    2*(v:Rat)*(3*α/C.jointFloor/(v:Rat))=6*α/C.jointFloor := by
  rw [Rat.div_def,Rat.div_def,Rat.div_def]
  have t := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  rw [Rat.mul_comm _ ((v:Rat)⁻¹),←Rat.mul_assoc,Rat.mul_assoc 2,t,Rat.mul_one]
  grind only

theorem ordinary_degree_eligible (M : Nat) (room : 6*α/C.jointFloor≤(M:Rat))
    (few : g≤2*v) :
    (Rows).length=v ∧ ∀ A∈Rows,A.Calibrated M ∧
      (∀ j,A.Far (rosterHome X.hub) j) ∧ A.arity=1 := by
  refine ⟨J.seat.degree_menu_length _ _ _ _ _ _ _ _,?_⟩
  intro a m
  have x := J.seat.degree_menu_calibrated Paint ink X.scaffoldPalette X.hub r price pr0 bound M
    ((ordinary_degree_bill α J C) ▸ room) few a m
  refine ⟨x.1,x.2,?_⟩
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  rfl

variable (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)


set_option maxHeartbeats 1400000 in
theorem settled_ordinary_color
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (rows : ∀ q∈Rows,q.Read Paint M.d M.k M.ω M.σ δ e)
    (few : g≤2*v) (e0 : 0≤e) (y : Fin v) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
    H.uncoloredDegree y-H.degreeErase y-((v:Rat)*(v:Rat))*(3*δ+(6*α/C.jointFloor)*e)≤
      H.incidentPlan y := by
  intro H
  have eq := settled_pinSeed_eq T t scale protect r run reached empty gfar home rad
    cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
  have source (a : Fin D.jobs.length) : (H.cell a).source=J.seat.law a :=
    congrFun (congrArg (fun S : BulkSeed R v 5 => S.law) eq) a
  have pos (i : Fin g) (z : Fin v) : 0<(Paint).density (guestSlotPort i z,ink) :=
    by have f := C.joint_floor.1;have l := ordinary_slot_supply T t scale protect i z;grind only
  have read := H.degree_registered_readout J.seat rfl source price pr0 bound M.d M.k M.ω
    rfl pos δ e rows y
  have norm := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at norm
  have cost' := Rat.mul_le_mul_of_nonneg_right norm pr0
  rw [ordinary_degree_bill α J C] at cost'
  have fee := BulkColumn.weighted_slot_cost y ink
    (J.seat.degreeCoefficient Paint ink X.scaffoldPalette X.hub r y) price pr0 (bound y)
    Paint (6*α/C.jointFloor) cost'
  have e' := Rat.mul_le_mul_of_nonneg_right fee e0
  have b' : 3*δ+
      (J.seat.degreeColumn Paint ink X.scaffoldPalette X.hub r y price pr0 (bound y)).cost
        Paint*e≤3*δ+6*α/C.jointFloor*e := Rat.add_le_add_left.mpr e'
  have a := Rat.mul_le_mul_of_nonneg_left b'
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) (Rat.natCast_nonneg (a:=v)))
  change H.uncoloredDegree y-H.degreeErase y-((v:Rat)*(v:Rat))*(3*δ+
    (J.seat.degreeColumn Paint ink X.scaffoldPalette X.hub r y price pr0 (bound y)).cost Paint*e)≤_ at read
  exact Rat.le_trans (by grind only) read

end BHPT.AtomPrep.AtomDecomposition.Expansion
