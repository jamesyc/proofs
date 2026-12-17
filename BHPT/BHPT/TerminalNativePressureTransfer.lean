module
public import BHPT.TerminalNativeLocalPayment
public import BHPT.AtomBulkFinishDoorPlain

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkMenu
open Coins Nibble Binary BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c} {S : AtomTemplate v g}
    (J : BulkMenu S P) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : J.LocalAdmitted st σ)

private theorem provisional_admitted : J.provisional.Admitted st σ :=
  ⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩
include a

/-- A word coefficient measured on the preactivation bank passes
unchanged to the positive words of the exact operational ledger. -/
theorem weighted_provisional (f : Trace v→Rat) :
    ((allAtomRealizations S).map fun R => J.realWeight st σ R.tuple*f R.tuple).sum =
      ((allAtomRealizations (beforeActivation S)).map fun R =>
        J.provisional.realWeight st σ R.tuple*f R.tuple).sum :=
  (J.admitted_sum_local st σ a f).trans
    (J.provisional.admitted_sum st σ (J.provisional_admitted st σ) f).symm

theorem stock_provisional : J.stock st σ=J.provisional.stock st σ := by
  simpa only [stock,Rat.mul_one] using J.weighted_provisional st σ a (fun _=>1)

theorem probability_provisional (H : BulkPattern v) :
    J.probability st σ H=J.provisional.probability st σ H := by
  unfold probability withPattern
  rw [J.stock_provisional st σ a]
  exact congrArg (fun x => x/J.provisional.stock st σ)
    (J.weighted_provisional st σ a (fun X => indicator (fits H X)))

theorem at_slot_provisional (i : Fin g) (y : Fin v) :
    J.atSlot st σ i y=J.provisional.atSlot st σ i y := by
  unfold atSlot
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (if S.guest=i then J.role st σ x y else 0)=
    (if S.guest=i then J.provisional.role st σ x y else 0)
  unfold role
  rw [J.probability_provisional st σ a]
  rfl

theorem at_physical_provisional (b : Edge v) :
    J.atPhysical st σ b=J.provisional.atPhysical st σ b := by
  have arc (e : LocalEdge S) (y z : Fin v) :
      J.arc st σ e y z=J.provisional.arc st σ e y z := by
    unfold BulkMenu.arc
    change (match edgeWord S e y z with | none => 0 | some H => J.probability st σ H)=
      (match edgeWord S e y z with | none => 0 | some H => J.provisional.probability st σ H)
    split
    · rfl
    · exact J.probability_provisional st σ a _
  unfold atPhysical
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [arc,arc]

end BHPT.AtomPrep.PinMerge.BulkMenu

namespace BHPT.AtomPrep.PinMerge.BulkProgram
open Coins Nibble Binary
variable {v g c j : Nat} {P : BulkPaint v g c} {F : Fin j→AtomTemplate v g}
    (U : BulkProgram F P) (st : BulkStatus v g) (σ : BulkTape v g c)

def preactivation : BulkProgram (fun a => beforeActivation (F a)) P :=
  ⟨fun a => (U.menu a).provisional⟩

/-- Both exact pressure tests transport from the before-activation
view, preserving the same probabilities and the same positive
physical/guest support of every certified contribution. -/
theorem pressure_from_preactivation (admitted : ∀ a,(U.menu a).LocalAdmitted st σ)
    (slots : ∀ i y,((List.finRange j).map fun a =>
      (U.preactivation.menu a).atSlot st σ i y).sum≤1)
    (physical : ∀ f,((List.finRange j).map fun a =>
      (U.preactivation.menu a).atPhysical st σ f).sum≤1) :
    (∀ i y,((List.finRange j).map fun a => (U.menu a).atSlot st σ i y).sum≤1) ∧
    (∀ f,((List.finRange j).map fun a => (U.menu a).atPhysical st σ f).sum≤1) := by
  constructor
  · intro i y
    rw [List.map_congr_left (g:=fun a => (U.preactivation.menu a).atSlot st σ i y)
      (fun a _ => (U.menu a).at_slot_provisional st σ (admitted a) i y)]
    exact slots i y
  · intro f
    rw [List.map_congr_left (g:=fun a => (U.preactivation.menu a).atPhysical st σ f)
      (fun a _ => (U.menu a).at_physical_provisional st σ (admitted a) f)]
    exact physical f

end BHPT.AtomPrep.PinMerge.BulkProgram

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState
variable {v g K n w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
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

noncomputable def provisionalCell (a : Fin D.jobs.length) :
    BulkLocal (R.table P.cur.label (fun _ _=>true) (fun _=>true) a)
      (T.colors.bulkPaint t scale protect) SColorScale.ink (rosterHome X.hub) r J.seat.p C.jointFloor :=
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let eq : boardShape (J:=J) u.val=R.table P.cur.label (fun _ _=>true) (fun _=>true) a :=
    board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true)
  (congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
    (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp
      (boardLocal T t scale protect X.scaffoldPalette r u.val u.property)

private theorem provisionalCell_book (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).book false =
      (settledMenu T t scale protect r run reach empty gfar home rad a false).provisional := by
  unfold provisionalCell settledMenu BulkMenu.installPermissions BulkMenu.provisional
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      let L' := (congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L
      L'.book false=(congrArg (fun S => BulkMenu S (T.colors.bulkPaint t scale protect)) eq).mp
        (L.book false) := by
    subst S; rfl
  exact aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))

private theorem provisionalCell_ground (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).ground =
      (X.scaffoldPalette.withEarlier X.hub r (R.prior P.cur.label a)).ground X.hub r := by
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      ((congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L).ground = L.ground := by
    subst S; rfl
  exact aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))

private theorem rooted_eq {S : AtomTemplate v g} (a b : RootedBulk S)
    (p : a.parent=b.parent) (i : a.primary=b.primary) : a=b := by
  cases a
  cases b
  simp_all

private theorem provisionalCell_root (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).root =
      R.rooted P.cur.label (fun _ _=>true) (fun _=>true) a := by
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      let H := (congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L
      H.root.parent=(R.origin a).parent ∧ H.root.primary=(R.origin a).primary := by
    subst S
    exact ⟨rfl,rfl⟩
  obtain ⟨one,two⟩ := aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))
  exact rooted_eq _ _ one two


open scoped Classical in
noncomputable def provisionalPressureBoard {L : Fin g→Nat} (cost : D.Costed w N L) (d b : Nat) (α : Rat) (α1 : 1≤α)
    (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤d)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r d b α α1 rate cap thin)
      st σ δ e ε μ) : BulkBoard R v 5 where
  label := P.cur.label
  slots := fun _ _ => true
  edges := fun _ => true
  paint := T.colors.bulkPaint t scale protect
  ink := SColorScale.ink
  reach := r
  degree := d
  edits := b+2*(d+1)^r
  p := J.seat.p
  floor := C.jointFloor
  amp := α
  δ := δ
  error := e
  ε := ε
  μ := μ
  rate := rate
  bank := publicBoard T t scale protect X.scaffoldPalette r d b α α1 rate cap thin
  status := st
  tape := σ
  window := win
  sparse := X.scaffoldPalette
  supply := T.colors.ink_supply t scale protect _
  prior := R.prior P.cur.label
  cell := provisionalCell T t scale protect r run reach empty gfar home rad
  shape := provisionalCell_root T t scale protect r run reach empty gfar home rad
  space := provisionalCell_ground T t scale protect r run reach empty gfar home rad
  admitted a := by
    refine ⟨?_,⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩⟩
    have q := congrArg BulkMenu.item (provisionalCell_book T t scale protect r run reach empty gfar home rad a)
    have listed := settled_menu_registered T t scale protect r run reach empty gfar home rad
      cost d b α α1 rate cap thin a false
    exact Eq.mpr (congrArg (fun u => u∈(publicBoard T t scale protect X.scaffoldPalette r d b α α1 rate cap thin).jobs) q)
      listed


/-- The actual settled ordinary program has the two matching
pressure inequalities whenever its exact provisional native bill
is paid. All report quantities refer to the same labels, prior
histories, source laws, stock and color tape. No global no-erasure
hypothesis on the installed masks is used. -/
theorem settled_pressure_from_banked (v0 : 0<v) {L : Fin g→Nat} (cost : D.Costed w v L)
    (within : ∀ i,(F i).order≤v)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ err : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    (∀ a,(S.menu a).LocalAdmitted st σ)→
    (∀ i y,(H.census i y _ H.plain_coeffs).Banked err)→
    (∀ i y z,y≠z→(H.inner i y z).Banked err)→
    (∀ i y,H.room err i y≤(v:Rat))→
    (∀ f,H.balance f (H.paired err f)≤(v:Rat)^2)→
    (∀ i y,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atSlot st σ i y).sum≤1) ∧
    (∀ f,((List.finRange D.jobs.length).map fun a =>
      (S.menu a).atPhysical st σ f).sum≤1) := by
  intro H S ad slots pairs slotBudget physBudget
  have eq (a : Fin D.jobs.length) :
      (H.policyAt H.noChanges false).menu a=(S.preactivation.menu a) := by
    change (H.cell a).menu (H.noChanges a) false=_
    rw [show H.noChanges a=SpurChain.plain (H.cell a).root from rfl,BulkLocal.plain_menu]
    exact provisionalCell_book T t scale protect r run reach empty gfar home rad a
  apply S.pressure_from_preactivation st σ ad
  · intro i y
    have h := H.slot_from_price cost (within i) (by rfl) v0 y (slots i y) (slotBudget i y)
    change ((List.finRange D.jobs.length).map fun a =>
      ((H.policyAt H.noChanges false).menu a).atSlot st σ i y).sum≤1 at h
    have each (a : Fin D.jobs.length) :
        ((H.policyAt H.noChanges false).menu a).atSlot st σ i y=
          (S.preactivation.menu a).atSlot st σ i y :=
      congrArg (fun W => W.atSlot st σ i y) (eq a)
    exact Eq.mp (congrArg (fun x : List Rat => x.sum≤1)
      (List.map_congr_left (fun a _ => each a))) h
  · intro f
    have h : H.wholeAt H.noChanges f≤1 := by
      apply H.capacity_of_bill H.noChanges cost H.current_plain v0 f _ _ (physBudget f)
      intro i
      have ne := f.low_ne_high
      rw [H.inward_plain,H.inward_plain]
      exact H.actual_inside cost (within i) _ _ (pairs i _ _ ne) (pairs i _ _ (Ne.symm ne))
    change ((List.finRange D.jobs.length).map fun a =>
      ((H.policyAt H.noChanges false).menu a).atPhysical st σ f).sum≤1 at h
    have each (a : Fin D.jobs.length) :
        ((H.policyAt H.noChanges false).menu a).atPhysical st σ f=
          (S.preactivation.menu a).atPhysical st σ f :=
      congrArg (fun W => W.atPhysical st σ f) (eq a)
    exact Eq.mp (congrArg (fun x : List Rat => x.sum≤1)
      (List.map_congr_left (fun a _ => each a))) h


private theorem provisionalCell_source (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).source=J.seat.law a := by
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      ((congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L).source = L.source := by
    subst S; rfl
  exact aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))

private theorem seat_plan_eq (S Z : SeatPlan R v) (p : S.p=Z.p) (law : S.law=Z.law) : S=Z := by
  cases S
  cases Z
  simp only at p law
  subst_vars
  congr

/-- Half of the slot reserve is not needed here: the native base
ordinary demand leaves the full posted κ/20 fractional headroom
on the provisional normalized slot price. Only measured error is
still charged against this headroom. -/
theorem settled_slot_headroom {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ) (i : Fin g) (y : Fin v) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    H.slotPrice i y*H.ideal i y (fun _ _ => 1)≤(1-C.κ/20)*(v:Rat) := by
  intro H
  have matchSeat : H.before=J.seat :=
    seat_plan_eq _ _ rfl (funext (provisionalCell_source T t scale protect r run reach empty gfar home rad))
  have demand := T.seat_paid H matchSeat i y
  let lam := C.κ/20
  let u := T.colors.ordinary i y
  have lam0 : 0<lam := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide))
  have u0 := T.colors.ordinary_nonneg i y
  have d0 : 0<u+lam := by grind
  have upper : u+lam≤1 := by
    have pin := T.colors.pin_nonneg i y
    have term := T.colors.terminal_nonneg i y
    have all := T.colors.combined i y
    change T.colors.pin i y+u+T.colors.terminal i y≤1-C.κ/2 at all
    dsimp [lam]
    have p := C.κ0
    grind
  have hPrice : H.slotPrice i y≤(u+lam)⁻¹ := by
    unfold BulkBoard.slotPrice
    split
    · change slotFactor (T.colors.bulkPaint t scale protect) st σ (0:Fin 5) i y≤_
      unfold slotFactor rawFactor
      rw [T.colors.exact_color_density,T.colors.slot_colors]
      change BulkSlice.BulkPaintRead st σ (T.colors.bulkPaint t scale protect) (guestSlotPort i y,0)/(u+lam)≤_
      rw [Rat.div_def]
      have t := Rat.mul_le_mul_of_nonneg_right
        (finite_color_term_unit (T.colors.bulkPaint t scale protect).stock st (guestSlotPort i y,0) σ).2
        (Rat.le_of_lt (Rat.inv_pos.mpr d0))
      rwa [Rat.one_mul] at t
    · exact Rat.le_of_lt (Rat.inv_pos.mpr d0)
  have budget : u*(u+lam)⁻¹≤1-lam := by
    apply Rat.le_of_mul_le_mul_right _ d0
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt d0),Rat.mul_one]
    have f := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt lam0)
    rw [Rat.mul_one] at f
    grind
  have v1 := Rat.natCast_pos.mpr J.v0
  have pay : H.ideal i y (fun _ _=>1)=u*(v:Rat) := by
    change u=_ at demand
    have t := congrArg (fun z : Rat=>z*(v:Rat)) demand
    rw [Rat.mul_assoc (H.ideal i y (fun _ _=>1)),Rat.inv_mul_cancel _ (Rat.ne_of_gt v1),Rat.mul_one] at t
    exact t.symm
  rw [pay,←Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt v1)
  exact Rat.le_trans (by rw [Rat.mul_comm]; exact Rat.mul_le_mul_of_nonneg_left hPrice u0) budget

end BHPT.AtomPrep.AtomDecomposition.Expansion
