module
public import BHPT.SolSettledWeightedOrdinary
public import BHPT.SolInvoiceRowRoom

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
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "st" => BulkGauge.state paint d keep ω
local notation "G" => provisionalPressureBoard T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win
local notation "S" => settledProgram T t scale protect r run reach empty gfar home rad false
local notation "suite" => settledWeightedWatches T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1
local notation "raw" => rawTerminalSlots paint st σ 1
local notation "geo" => rawTerminalGraph paint st σ 1
local notation "allSurveys" => T.weightedTerminalSurveys a0 a1 raw geo

local notation "dp(" y "," z ")" => (T.weightedDirectionColumn t scale protect a0 a1 y z)
local notation "sp(" i "," z ")" => (T.weightedSlotColumn t scale protect a0 a1 i z)
local notation "thinBill" => (2*(C.κ/20)⁻¹)*(v:Rat)⁻¹

private theorem weighted_normal_pos : 0<C.κ/20 :=
  Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))

include J in
private theorem weighted_column_bound : 0≤thinBill :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (weighted_normal_pos (C:=C)))))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))

set_option maxHeartbeats 2500000 in
theorem settled_weighted_direction_print (y z : Fin v)
    (seen : (dp(y,z)).Read paint d keep ω σ δ e) :
    let V := Survey.direction T a0 a1 raw y z
    Box (V.forecast G J.route-V.paper G J.route) (((v:Rat)*(v:Rat))*
      (3*δ+(dp(y,z)).cost paint*e+
        (((X.bound.fixedDegree+1)^(G).reach+X.columnCap:Nat):Rat)*thinBill)) := by
  intro V
  have book : (G).before=J.seat :=
    native_before_interior T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  let fn := fun u=>(T.rows a).weight u y z
  exact J.direction_printed_column G 1 y z fn (fun u=>T.boxed a0 a1 u y z)
    (fun i=>TipPlan.gate T.colors i z) book d keep ω rfl (C.κ/20) weighted_normal_pos
    (fun i=>T.direction_normal_floor t scale protect i y)
    (fun i=>T.direction_terminal_pos t scale protect i z)
    (fun i=>T.direction_actual_gate t scale protect i z) rfl rfl thinBill (weighted_column_bound (J:=J))
    (J.ordinary_direction_coeff paint SColorScale.ink.ordinarySlot 1 y z fn (C.κ/20) weighted_normal_pos
      (fun i=>T.direction_normal_floor t scale protect i y)
      (fun i=>T.direction_terminal_pos t scale protect i z) (fun u=>T.boxed a0 a1 u y z)) δ e seen

set_option maxHeartbeats 2500000 in
theorem settled_weighted_slot_print (i : Fin g) (z : Fin v)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (seen : (sp(i,z)).Read paint d keep ω σ δ e) :
    let V := Survey.slot T a0 a1 geo i z
    Box (V.forecast G J.route-V.paper G J.route) (((v:Rat)*(v:Rat))*
      (3*δ+(sp(i,z)).cost paint*e+(2*(2*C.ε*C.stock⁻¹)+2*(v:Rat)⁻¹)+((G).radius:Rat)*thinBill)) := by
  intro V
  have book : (G).before=J.seat :=
    native_before_interior T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win
  let fn := fun u y=>(T.rows a).weight u y z
  have Gthin : (G).Sparse := fun x=>Nat.le_trans (thin x) (Nat.le_add_right _ _)
  have bias0 : 0≤2*C.ε*C.stock⁻¹ := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt C.ε0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (SColorTargets.stock_pos (C:=C))))
  have diag : Box (TipPlan.density T.colors (z,z)) 1 :=
    let p := TipPlan.physical_at T.colors a0 a1 z z
    ⟨Rat.le_trans (by decide) (Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt a0) (Rat.le_of_lt C.δ0)) p.1),p.2⟩
  exact J.slot_printed_row G 1 i z fn (fun u y=>T.boxed a0 a1 u y z)
    (fun y=>TipPlan.density T.colors (y,z)) book d keep ω rfl (C.κ/20) weighted_normal_pos
    (T.direction_normal_floor t scale protect i)
    (fun y ne=>T.slot_terminal_edge_pos t scale protect y z ne)
    (2*C.ε*C.stock⁻¹) bias0 (fun y ne=>T.slot_terminal_forecast_bias t scale protect sym y z ne)
    diag Gthin thinBill (weighted_column_bound (J:=J))
    (J.ordinary_slot_coeff paint SColorScale.ink.ordinarySlot 1 i z fn (C.κ/20) weighted_normal_pos
      (T.direction_normal_floor t scale protect i)
      (fun y ne=>T.slot_terminal_edge_pos t scale protect y z ne) (fun u y=>T.boxed a0 a1 u y z)) δ e seen

end BHPT.AtomPrep.AtomDecomposition.Expansion
