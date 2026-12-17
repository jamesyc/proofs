module
public import BHPT.TerminalNativeAdmissionScope
public import BHPT.AtomBulkFinishDoorInvoice

public import BHPT.TerminalSettledBoardGeometry

@[expose] public section
namespace BHPT.AtomPrep.PinMerge.PublicBulk
open Coins Nibble Binary

variable {v g c j K D b r t d n ℓ G h : Nat} {α ρ ε μ δ e M η : Rat}
  {P : BulkPaint v g c} {F : Fin j→AtomTemplate v g}
  {st : BulkStatus v g} {σ : BulkTape v g c}
  {A : PublicBulk P K D b r α ρ}

/-- The matching engine needs only the exact observed stock and
its support. It does not require unavailable addresses outside an
enrolled positive word to have received zero ordinary ink. -/
theorem coupon_local (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (U : BulkProgram F P)
    (listed : ∀ a,(U.menu a).item∈A.jobs)
    (active : ∀ a,(U.menu a).LocalAdmitted st σ) (ε0 : 0<ε)
    (room : bulkFenceMultiplier K (α^K) ε*
      (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v)
    (slack : μ+rowError K α ρ δ e+ε≤1) :
    RawCoupon st σ U (bulkPointConstant K (α^K) ρ) μ (rowError K α ρ δ e) := by
  refine ⟨fun a => ?_,fun a => (read_raw chosen e0 (listed a)).1,fun a => ?_⟩
  · have cal := (bounds (listed a)).1
    exact (U.menu a).cut_cap _ _ cal.rank cal.prior A.positive A.probability cal.floor
  · rw [(U.menu a).no_erasure_local st σ (active a),Rat.add_zero]
    exact Rat.le_trans (Rat.add_le_add_left.mpr
      (transfer_local chosen e0 (listed a) (active a) ε0 room).2.1) slack

/-- Native ordinary payment on the actual operational templates.
The same source catalogue, samples, two live tables, compatibility
and pressure checks are used by the existing matching engine. -/
theorem pay_local (N : bulkPaidCutoff K c d G h α ρ ε μ M η≤v)
    (z : BulkSizes v G h D b r n ℓ)
    (chosen : A.Sample st σ δ e) (e0 : 0≤e) (α1 : 1≤α)
    (ε0 : 0<ε) (μ0 : 0<μ) (M1 : 1≤M) (η0 : 0<η)
    (slack : μ+rowError K α ρ δ e+ε≤1)
    (U V : BulkProgram F P) (colors : BulkPalette U V)
    (main : ∀ a,(U.menu a).item∈A.jobs ∧ (U.menu a).LocalAdmitted st σ)
    (aux : ∀ a,(V.menu a).item∈A.jobs ∧ (V.menu a).LocalAdmitted st σ)
    (cap : t*v.log2^3≤v) (guests : g≤2*v)
    (attached : ∀ a,(F a).attached) (boundary : BulkBoundaryCap F t)
    (degree : ∀ t : AtomChoice F,∀ x,Binary.count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=F) t.1 then 2 else 0))
    (slots : ∀ i y,((List.finRange j).map fun a =>
      (U.menu a).atSlot st σ i y).sum≤1)
    (physical : ∀ f,((List.finRange j).map fun a =>
      (U.menu a).atPhysical st σ f).sum≤1)
    (tests : List (BulkWatch F)) (meter : ∀ W∈tests,BulkMeter F M W) (many : tests.length≤v^d) :
    ∃ B : State (atomChoiceHypergraph (U.live st σ)),
    ∃ result : BulkReceipt (U.live st σ) (V.live st σ) B
      (PinColor.copiesAt v (bulkHostFraction K (bulkPointConstant K (α^K) ρ) μ M η)),
    ∀ W∈tests, Box (W.cost result.paid.choices -
      W.mean (U.live st σ) (U.normalized st σ)) (η*(v:Rat)) := by
  have tg : bulkTestCutoff K c G h α ρ ε≤v := Nat.le_trans (Nat.le_max_left ..) N
  let L := bulkPointConstant K (α^K) ρ
  have order : bulkMatchingCutoff K d L μ M L μ η≤v := Nat.le_trans (Nat.le_max_right ..) N
  obtain ⟨large,_,room⟩ := bulk_test_size tg z
  have a := coupon_local chosen e0 U (fun i => (main i).1) (fun i => (main i).2) ε0 room slack
  have b := coupon_local chosen e0 V (fun i => (aux i).1) (fun i => (aux i).2) ε0 room slack
  have cap0 : 0≤L := by
    unfold L bulkPointConstant
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.pow_nonneg (by grind))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos A.positive)))
  have norm : ∀ i,0<(U.menu i).stock st σ := by
    intro i
    have lower := (transfer_local chosen e0 (main i).1 (main i).2 ε0 room).1.1
    grind
  exact realize_live_tables st σ K t d L μ M L μ η _ _ U V colors a b cap0 μ0 M1 cap0 μ0 η0
    (by omega) order cap guests (fun i => (bounds (main i).1).1.rank)
    (fun i => (bounds (main i).1).2) attached boundary degree
    (U.capacity st σ norm slots physical) tests meter many

end BHPT.AtomPrep.PinMerge.PublicBulk

namespace BHPT.AtomPrep.PinMerge.BulkMenu
open Coins Nibble Binary
variable {v g c : Nat} {P : BulkPaint v g c} {S : AtomTemplate v g}

/-- Activate the operational masks on the same template. All
public reads and laws are retained definitionally. -/
def installPermissions (T : AtomTemplate v g) (J : BulkMenu (beforeActivation T) P) : BulkMenu T P where
  order := J.order
  positive := J.positive
  incident := J.incident
  slot := J.slot
  edge := J.edge
  mask := J.mask
  ideal := J.ideal
  rate := J.rate
  rate0 := J.rate0
  room := J.room

theorem installPermissions_item (T : AtomTemplate v g) (J : BulkMenu (beforeActivation T) P) :
    (J.installPermissions T).item=⟨beforeActivation T,J⟩ := rfl

end BHPT.AtomPrep.PinMerge.BulkMenu

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge Nibble Coins PinColor FamilyAnchorState
variable {v g K n w N : Nat} {F : Family g} {D U : AtomDecomposition F K} {L : Fin g→Nat}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (h : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

noncomputable def settledInstalled := P.physical.install good (h.length_done run).2

noncomputable def settledTable (a : Fin D.jobs.length) : AtomTemplate v g :=
  let I := settledInstalled run h
  R.table I.label I.slotOK I.edgeOK a

noncomputable def settledKey (a : Fin D.jobs.length) (aux : Bool) :
    {e : NativeBoardKey D v // BoardAdmissible (J:=J) r e} :=
  ⟨⟨a,R.nativeBoardFixed P.cur.label a,R.prior P.cur.label a,aux⟩,
    settled_board_admissible run h empty gfar home r rad a aux⟩

/-- Activate exactly the matched catalogue entry using the reachable
history's real vertex and physical ledgers; no labels or coins are
chosen at this step. -/
noncomputable def settledMenu (a : Fin D.jobs.length) (aux : Bool) :
    BulkMenu (settledTable (R:=R) run h a) (T.colors.bulkPaint t scale protect) :=
  let I := settledInstalled run h
  let Q := settledTable (R:=R) run h a
  let u := settledKey (J:=J) r run h empty gfar home rad a aux
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  let eq : boardShape (J:=J) u.val=beforeActivation Q :=
    board_shape_recovers (J:=J) P.cur.label a aux I.slotOK I.edgeOK
  ((congrArg (fun S => BulkMenu S (T.colors.bulkPaint t scale protect)) eq).mp
    (L.book aux)).installPermissions Q

private theorem settle_menu_registered_key (a : Fin D.jobs.length) (aux : Bool) :
    (settledMenu T t scale protect r run h empty gfar home rad a aux).item=
      boardEntry T t scale protect X.scaffoldPalette r
        (settledKey (J:=J) r run h empty gfar home rad a aux) := by
  unfold settledMenu boardEntry
  rw [BulkMenu.installPermissions_item]
  let I := settledInstalled run h
  let u := settledKey (J:=J) r run h empty gfar home rad a aux
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  let Q := settledTable (R:=R) run h a
  have eq : boardShape (J:=J) u.val=beforeActivation Q :=
    board_shape_recovers (J:=J) P.cur.label a aux I.slotOK I.edgeOK
  have aux (S : AtomTemplate v g) (q : boardShape (J:=J) u.val=S) :
      (⟨S,(congrArg (fun S => BulkMenu S (T.colors.bulkPaint t scale protect)) q).mp
        (L.book aux)⟩ : MenuItem (T.colors.bulkPaint t scale protect))=(L.book aux).item := by
    subst S
    rfl
  exact aux _ eq

theorem settled_menu_registered (cost : D.Costed w N L) (d b : Nat) (α : Rat) (α1 : 1≤α)
    (rate : (v:Rat)*J.seat.p≤α) (cap : ∀ x,(rosterIncidence X.hub x).length≤d)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (a : Fin D.jobs.length) (aux : Bool) :
    (settledMenu T t scale protect r run h empty gfar home rad a aux).item∈
      (publicBoard T t scale protect X.scaffoldPalette r d b α α1 rate cap thin).jobs := by
  rw [settle_menu_registered_key]
  exact public_board_registered T t scale protect X.scaffoldPalette r d b α α1 rate cap thin _
    (native_board_registered R cost P.cur.label a aux) _


theorem settled_menu_static (a : Fin D.jobs.length) (aux : Bool) :
    (settledMenu T t scale protect r run h empty gfar home rad a aux).Static
      (((X.scaffoldPalette.withEarlier X.hub r (R.prior P.cur.label a)).ground X.hub r).exclusions
        (settledTable (R:=R) run h a)) := by
  unfold settledMenu
  let I := settledInstalled run h
  let u := settledKey (J:=J) r run h empty gfar home rad a aux
  let Q := (X.scaffoldPalette.withEarlier X.hub r (R.prior P.cur.label a)).ground X.hub r
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  let M := L.book aux
  let S := settledTable (R:=R) run h a
  have p (H : AtomTemplate v g) (eq : boardShape (J:=J) u.val=H) :
      let M' := (congrArg (fun S => BulkMenu S (T.colors.bulkPaint t scale protect)) eq).mp M
      M'.Static (Q.exclusions H) := by
    subst H
    exact L.fence aux
  have b := p (beforeActivation S)
    (board_shape_recovers (J:=J) P.cur.label a aux I.slotOK I.edgeOK)
  exact ⟨b.mask,b.inside,b.injective⟩

theorem settled_menu_inks (a : Fin D.jobs.length) (aux : Bool) :
    let M := settledMenu T t scale protect r run h empty gfar home rad a aux
    (∀ x,M.slot x=SColorScale.ink.slot aux) ∧
    (∀ f,M.edge f=if aux then SColorScale.ink.backupEdge else
      if f.high.val<(settledTable (R:=R) run h a).free ∨
        f.high.val=(settledTable (R:=R) run h a).free+(R.origin a).primary
      then SColorScale.ink.ordinaryEdge else SColorScale.ink.secondary) := by
  unfold settledMenu
  let I := settledInstalled run h
  let u := settledKey (J:=J) r run h empty gfar home rad a aux
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  let M := L.book aux
  let S := settledTable (R:=R) run h a
  have p (H : AtomTemplate v g) (eq : boardShape (J:=J) u.val=H) :
      let M' := (congrArg (fun S => BulkMenu S (T.colors.bulkPaint t scale protect)) eq).mp M
      (∀ x,M'.slot x=SColorScale.ink.slot aux) ∧
      (∀ f,M'.edge f=if aux then SColorScale.ink.backupEdge else
        if f.high.val<H.free ∨ f.high.val=H.free+(R.origin a).primary
        then SColorScale.ink.ordinaryEdge else SColorScale.ink.secondary) := by
    subst H
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  exact p (beforeActivation S) (board_shape_recovers (J:=J) P.cur.label a aux I.slotOK I.edgeOK)

noncomputable def settledProgram (aux : Bool) :
    BulkProgram (settledTable (R:=R) run h) (T.colors.bulkPaint t scale protect) :=
  ⟨fun a => settledMenu T t scale protect r run h empty gfar home rad a aux⟩

noncomputable def settledPalette :
    BulkPalette (settledProgram T t scale protect r run h empty gfar home rad false)
      (settledProgram T t scale protect r run h empty gfar home rad true) where
  reserveSlot := SColorScale.ink.backupSlot
  reserveEdge := SColorScale.ink.backupEdge
  mainSlot a x := by
    change (settledMenu T t scale protect r run h empty gfar home rad a false).slot x≠_
    rw [(settled_menu_inks T t scale protect r run h empty gfar home rad a false).1]
    exact SColorScale.ink.fresh
  mainEdge a e _ := by
    change (settledMenu T t scale protect r run h empty gfar home rad a false).edge e≠_
    rw [(settled_menu_inks T t scale protect r run h empty gfar home rad a false).2]
    simp only [Bool.false_eq_true,ite_false]
    split
    · exact SColorScale.ink.paid
    · exact SColorScale.ink.direct
  backupSlot a x := (settled_menu_inks T t scale protect r run h empty gfar home rad a true).1 x
  backupEdge a e _ := by
    change (settledMenu T t scale protect r run h empty gfar home rad a true).edge e=_
    rw [(settled_menu_inks T t scale protect r run h empty gfar home rad a true).2]
    rfl


/-- Use the actual history's install masks. The old scaffold debit is
discharged by the registered geometry; only the newly paid/dyadic
parts need a genuine positive-color disjointness receipt. -/
theorem settled_menu_local_admission
    (st : BulkStatus v g) (σ : BulkTape v g 5)
    (pins : Fin g→List (Fin v)) (pinEdges : List (Edge v))
    (slots_exact : O=(fun i => X.occupied i++pins i))
    (edges_exact : E=X.skeletonEdges++pinEdges)
    (a : Fin D.jobs.length) (aux : Bool)
    (dynamic : let S := settledTable (R:=R) run h a
      let M := settledMenu T t scale protect r run h empty gfar home rad a aux
      ∀ V : AtomRealization (beforeActivation S),0<M.realWeight st σ V.tuple →
        (∀ x,V.atFree x∉pins S.guest++P.cur.S.newSlots S.guest) ∧
        ∀ e∈S.graph.edges,Edge.map V.embedding e∉pinEdges++P.cur.S.liveDirect) :
    (settledMenu T t scale protect r run h empty gfar home rad a aux).LocalAdmitted st σ := by
  intro V pos
  let M := settledMenu T t scale protect r run h empty gfar home rad a aux
  let S := settledTable (R:=R) run h a
  obtain ⟨x0,e0⟩ := X.painted_word_avoids_old M st σ _
    (settled_menu_static T t scale protect r run h empty gfar home rad a aux) V pos
  obtain ⟨x1,e1⟩ := dynamic V pos
  constructor
  · intro x
    change decide (V.atFree x∉O S.guest++P.cur.S.newSlots S.guest)=true
    have q : O S.guest=X.occupied S.guest++pins S.guest := congrFun slots_exact _
    rw [q,List.append_assoc]
    exact decide_eq_true (fun m => (List.mem_append.mp m).elim (x0 x) (x1 x))
  · intro e mem
    change decide (Edge.map V.embedding e∉E++P.cur.S.liveDirect)=true
    have q : E++P.cur.S.liveDirect=X.skeletonEdges++(pinEdges++P.cur.S.liveDirect) := by
      exact (congrArg (fun l => l++P.cur.S.liveDirect) edges_exact).trans (List.append_assoc ..)
    rw [q]
    exact decide_eq_true (fun m => (List.mem_append.mp m).elim (e0 e mem) (e1 e mem))

end BHPT.AtomPrep.AtomDecomposition.Expansion
