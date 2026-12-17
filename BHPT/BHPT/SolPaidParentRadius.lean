module
public import BHPT.TerminalNativeLocalPayment
public import BHPT.TerminalParentFar
public import BHPT.AtomBulkFinishSector

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary TerminalMoments
variable {v g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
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

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "S" => settledTable (R:=R) run reach
local notation "prog(" x ")" => settledProgram T t scale protect r run reach empty gfar home rad x

private theorem transported_mask {p : BulkPaint v g 5} {A B : AtomTemplate v g}
    (eq : A=B) (menu : BulkMenu A p) (x : Trace v) :
    ((congrArg (fun Q=>BulkMenu Q p) eq).mp menu).mask x=menu.mask x := by
  cases eq
  rfl

theorem settled_menu_keeps_guest_far (a : Fin D.jobs.length) (aux : Bool)
    (x : Trace v) (ok : (settledMenu T t scale protect r run reach empty gfar home rad a aux).mask x=true)
    (y : Fin v) (m : y∈x) :
    ¬Within (hubIncidence (rosterHome X.hub)) r (.inr ((S) a).guest) (.inl y) := by
  let I := settledInstalled run reach
  let Q := settledTable (R:=R) run reach a
  let k := settledKey (J:=J) r run reach empty gfar home rad a aux
  let L := boardLocal T t scale protect X.scaffoldPalette r k.val k.property
  let eq : boardShape (J:=J) k.val=beforeActivation Q :=
    board_shape_recovers (J:=J) P.cur.label a aux I.slotOK I.edgeOK
  change ((congrArg (fun Q => BulkMenu Q paint) eq).mp (L.book aux)).mask x=true at ok
  rw [transported_mask eq (L.book aux) x] at ok
  change (L.ground.exclusions (boardShape (J:=J) k.val)).pass x=true at ok
  have all := ((L.ground.clearance (boardShape (J:=J) k.val) x).mp ok).1.1 y m
  intro near
  have eqg := congrArg AtomTemplate.guest eq
  change (boardShape (J:=J) k.val).guest=Q.guest at eqg
  apply all
  rw [eqg]
  exact L.ground.inside _ _ near

set_option maxHeartbeats 650000 in
theorem settled_live_slot_far (st : BulkStatus v g) (σ : BulkTape v g 5)
    (aux : Bool) (q : AtomChoice (S)) (yes : q∈(prog(aux)).live st σ)
    {i : Fin g} {y : Fin v} (mem : (i,y)∈q.slots) :
    ¬Within (hubIncidence (rosterHome X.hub)) r (.inr i) (.inl y) := by
  obtain ⟨x,xm,eq⟩ := List.mem_map.mp mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp xm
  obtain ⟨ei,ey⟩ := Prod.mk.inj eq
  change ((S) q.1).guest=i at ei
  change q.2.atFree j=y at ey
  have xm : y∈q.2.tuple := by
    change y∈List.ofFn q.2.atFree
    rw [show List.ofFn q.2.atFree=(List.finRange _).map q.2.atFree by rw [List.finRange,List.map_ofFn]; rfl]
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,ey⟩
  let S₁ := settledMenu T t scale protect r run reach empty gfar home rad q.1 aux
  have pos : 0<S₁.realWeight st σ q.2.tuple := (prog(aux)).live_pos st σ yes
  have ok : S₁.legal q.2.tuple=true := by
    rcases S₁.realized_eq st σ q.2.tuple with e|⟨_,b,_⟩
    · exact False.elim (Rat.ne_of_gt pos e)
    · exact b
  have truth : S₁.mask q.2.tuple=true := (Bool.and_eq_true_iff.mp ok).2
  rw [←ei]
  exact settled_menu_keeps_guest_far T t scale protect r run reach empty gfar home rad
    q.1 aux q.2.tuple truth y xm

set_option maxHeartbeats 750000 in
theorem settled_paid_slot_far (st : BulkStatus v g) (σ : BulkTape v g 5)
    {Q : State (atomChoiceHypergraph ((prog(false)).live st σ))} {m : Nat}
    (paid : BulkReceipt ((prog(false)).live st σ) ((prog(true)).live st σ) Q m)
    {i : Fin g} {y : Fin v}
    (inQ : (i,y)∈(R.pay paid.paid).choices.flatMap AtomChoice.slots) :
    ¬Within (hubIncidence (rosterHome X.hub)) r (.inr i) (.inl y) := by
  have q := (R.rows_slots paid.paid.choices).mem_iff.mp inQ
  obtain ⟨u,inU,inSlot⟩ := List.mem_flatMap.mp q
  rcases paid.from_either inU with main|backup
  · exact settled_live_slot_far T t scale protect r run reach empty gfar home rad st σ false u main inSlot
  · exact settled_live_slot_far T t scale protect r run reach empty gfar home rad st σ true u backup inSlot

end BHPT.AtomPrep.AtomDecomposition.Expansion
