module
public import BHPT.TerminalPhysicalEdgeMenu

@[expose] public section

/-! Simultaneous physical-edge pressure on the settled native board. -/
namespace BHPT.AtomPrep.Decomp.Stage
open AtomDecomposition
variable {g K w l v : Nat} {F : Family g} (S : Stage F K w l v)

theorem paired_price (pos : 1≤l) (few : g≤2*v) (vp : 0<v) (sc : AnchorScale w K v)
    (within : ∀ i,(F i).order≤v) :
    S.uncut.RowPrice (S.uncut.tariff []) v v (5*K) (12*v) :=
  paired_source_price (S.uncut_costed pos) within S.uncut_sound.no_hub few vp S.uncut_cap sc.sparse

end BHPT.AtomPrep.Decomp.Stage

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun
variable {v g K n w c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p α τ : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (st : BulkStatus v g) (σ : BulkTape v g 5)
    (terms : DegreeTerms D v c₀ p)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ)
    (large : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ (C.jointFloor⁻¹*α))≤v)

noncomputable def physicalMenu : List run.Alarm :=
  run.nonhubMenu bal terms ++
  J.seat.edgeMenu (X.scaffoldPalette.ground X.hub r) (T.colors.bulkPaint t scale protect)
    SColorScale.ink st σ run bal cost J.same (T.colors.ink_supply t scale protect _)
    C.joint_floor.1 (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate
    price τ0 terms.lawful terms.rate large

theorem physical_menu_fee :
    ((T.physicalMenu t scale protect r run bal cost α1 rate st σ terms price τ0 large).map
      Alarm.cost).sum<1/8 := by
  rw [physicalMenu,List.map_append,List.sum_append]
  have h := J.seat.edge_menu_fee (X.scaffoldPalette.ground X.hub r)
    (T.colors.bulkPaint t scale protect) SColorScale.ink st σ run bal cost J.same
    (T.colors.ink_supply t scale protect _) C.joint_floor.1
    (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate price τ0 terms.lawful terms.rate large
  have d := run.nonhub_menu_fee bal terms
  grind

theorem physical_menu_pass {hist : Trace v}
    (pass : ∀ a∈T.physicalMenu t scale protect r run bal cost α1 rate st σ terms price τ0 large,
      a.fail P hist=false) :
    (∀ a∈run.nonhubMenu bal terms,a.fail P hist=false) ∧
    ∀ f : Edge v,J.seat.pairNoise (X.scaffoldPalette.ground X.hub r)
      (T.colors.bulkPaint t scale protect) SColorScale.ink st σ run f hist ≤ (v:Rat)*τ := by
  refine ⟨fun _ h => pass _ (List.mem_append_left _ h),?_⟩
  exact J.seat.edge_menu_pass (X.scaffoldPalette.ground X.hub r) (T.colors.bulkPaint t scale protect)
    SColorScale.ink st σ run bal cost J.same (T.colors.ink_supply t scale protect _)
    C.joint_floor.1 (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate price τ0 terms.lawful terms.rate
    large (fun _ h=>pass _ (List.mem_append_right _ h))

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun TipBook.Tape
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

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

    (τ : Rat) (η0 : 0≤η) (τ0 : 0<τ)
    (mean : let Q := X.scaffoldPalette.ground X.hub r
      let paint := T.colors.bulkPaint t scale protect
      let st := BulkGauge.state paint d keep ω
      ∀ f : Edge v,f.low∉Q.banned (.inl f.high) →
        (v:Rat)*J.seat.pairCompensator Q paint SColorScale.ink st σ run f hist -
          J.seat.pairTarget f ≤ (v:Rat)^2*η-(v:Rat)*((v:Rat)*τ))

variable (err : Rat) (I : D.Installed v) (fit : Fits n F) (guests : g≤2*v)
    {Z r₀} (old : ActualHubAllocation X.hub (X.actualPinPool Z r₀))
    (bal : A.cur.todoBalance W) {c₀ a pair hostCap load : Nat} (terms : DegreeTerms D v c₀ p)
    (ready : P.ShortReady X.hub r pair hostCap load)
    (initial : ∀ z,A.cur.measuredWeight (nonhubDegrees D) [z]≤a*v)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (large : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ (C.jointFloor⁻¹*α))≤v)
    (pass : let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
      ∀ a∈T.physicalMenu t scale protect r run bal cost α1 rate st σ terms price τ0 large,
        a.fail P hist=false)
    (param : BulkBoard.EdgePrecision w v K (a+loadMultiple c₀) (hostCap+load)
      α C.jointFloor μ C.ε δ e ε err)

include reg e0 room η0 mean I fit guests old ready initial pass param in
/-- The only remaining physical measurement is the signed old plus predictable
ledger. Both tag-host residuals are paid on the original adaptive history. -/
theorem settled_pressure_of_mean :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) d keep ω
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    (∀ a,(S.menu a).LocalAdmitted st σ)→
    (∀ i y,(H.census i y _ H.plain_coeffs).Banked err)→
    (∀ i y z,y≠z→(H.inner i y z).Banked err)→
    (∀ i y,H.room err i y≤(v:Rat))→
    (∀ i y,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atSlot st σ i y).sum≤1) ∧
    (∀ f,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atPhysical st σ f).sum≤1) := by
  intro st H S ad slots pairs slotBudget
  have h := T.physical_menu_pass t scale protect r run bal cost α1 rate st σ terms price τ0
    large pass
  exact settled_pressure_of_compensator T t scale protect r run reach empty gfar home rad cost
    D₀ b α α1 rate cap thin d keep ω σ δ e ε μ win within reg e0 η room ((v:Rat)*τ) η0
      mean h.2 err I fit guests old bal terms ready initial h.1 param ad slots pairs slotBudget

end BHPT.AtomPrep.AtomDecomposition.Expansion
