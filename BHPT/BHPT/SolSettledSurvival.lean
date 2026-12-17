module
public import BHPT.SolCroppedPrepaint
public import BHPT.SolNativeOrdinaryPay
public import BHPT.PhysicalActualPrice
public import BHPT.AtomAnchorNonterminalRun
public import BHPT.AtomBulkFinishProtected
public import BHPT.TerminalTailSameTape
public import BHPT.AtomDecompMpay

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState FamilyAnchorState.NativeAnchorRun Binary TerminalMoments BulkSnapshot
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {Z : List (Fin v)} {r₀ : Nat} (pin : ActualHubAllocation X.hub (X.actualPinPool Z r₀))
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v (X.oldSlots pin) (X.oldEdges pin)} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    (d : Nat) (keep : BulkKeep v g) (ω : PlanAddress (B.prepared t keep).colored.length→Bool)
    (σ : BulkTape v g 5)

private noncomputable abbrev Paint := T.colors.bulkPaint t scale protect
private noncomputable abbrev tapeState := BulkGauge.state (Paint T t scale protect) d keep ω
private noncomputable abbrev notTerm :=
  notTerminal (T.colors.stock t scale protect) (tapeState T t scale protect d keep ω) σ

/-- Only the physical prepaint skeleton and its occupied slots can
damage the original terminal color. Every subsequent paid portion,
including backups, uses a genuinely different color. -/
noncomputable def settled_full_terminal_survival
    (names : B.named (rosterHome X.hub))
    (prov : ∀ h j,∃ q∈nativeHubSelectedCopies B t d keep ω h.val,
      pin.assigned h j=B.fiberName (rosterHome X.hub) names t keep q)
    (init : KeepsNew (notTerm T t scale protect d keep ω σ) A)
    (I : NativeAnchorState D v (X.oldSlots pin) (X.oldEdges pin)→Prop)
    (XRule : StepRule D v (X.oldSlots pin) (X.oldEdges pin) p)
    (rule : run.Consistent I (fun V i h row => row.tags=(aux (T.actualAnchor t scale protect)).tags
      (tapeState T t scale protect d keep ω) σ ∧ XRule V i h row))
    {Q : State (atomChoiceHypergraph ((settledProgram T t scale protect r run reach empty gfar home rad false).live
      (tapeState T t scale protect d keep ω) σ))}
    {M : Nat}
    (paid : BulkReceipt
      ((settledProgram T t scale protect r run reach empty gfar home rad false).live (tapeState T t scale protect d keep ω) σ)
      ((settledProgram T t scale protect r run reach empty gfar home rad true).live (tapeState T t scale protect d keep ω) σ)
      Q M) :
    let H := (settledInstalled run reach).layout.frame (R.pay paid.paid)
    {M : ProtectedSurvival (notTerm T t scale protect d keep ω σ)
      (Leaf.paidResidual H) (Leaf.unpaidSeats H) // M.old=X.skeletonEdges ∧ M.masked=X.occupied} := by
  let V := Paint T t scale protect
  let st := tapeState T t scale protect d keep ω
  let k := notTerm T t scale protect d keep ω σ
  have terminal (u : NativePort v g) : (V.stock u).terminal=1 := rfl
  have bk := pin.away_terminal B names t d keep ω (T.colors.stock t scale protect) σ prov
  let Q₀ := aux (T.actualAnchor t scale protect)
  have privateQ : Q₀.PrivateInk := by
    constructor <;> intros <;> change (2:Fin 5)≠1 <;> decide
  have latest := run.reached_away_terminal Q₀ privateQ st σ init I XRule rule reach
  have nonterm (u : NativePort v g) (a : Fin 5) (e : V.color st σ u=some a) (na : a≠1) :
      k u=true := by
    cases no : k u
    · have h := (not_terminal_false V.stock st σ u).mp no
      rw [terminal] at h
      exact False.elim (na (Option.some.inj (e.symm.trans h)))
    · rfl
  have spentEdge e (m : e∈paid.paid.choices.flatMap AtomChoice.edges) : k (physicalPort e)=true := by
    obtain ⟨a,ma,me⟩ := List.mem_flatMap.mp m
    rcases paid.from_either ma with main|backup
    · obtain ⟨q,_,eq⟩ := (settledProgram T t scale protect r run reach empty gfar home rad false).edge_color st σ a main e me
      refine nonterm _ _ eq ?_
      change (settledMenu T t scale protect r run reach empty gfar home rad a.1 false).edge q≠1
      rw [(settled_menu_inks T t scale protect r run reach empty gfar home rad a.1 false).2]
      simp only [Bool.false_eq_true,ite_false]
      split <;> decide
    · obtain ⟨q,_,eq⟩ := (settledProgram T t scale protect r run reach empty gfar home rad true).edge_color st σ a backup e me
      refine nonterm _ _ eq ?_
      change (settledMenu T t scale protect r run reach empty gfar home rad a.1 true).edge q≠1
      rw [(settled_menu_inks T t scale protect r run reach empty gfar home rad a.1 true).2]
      simp only [ite_true]
      decide
  have spentSlot a (m : a∈paid.paid.choices.flatMap AtomChoice.slots) : k (guestSlotPort a.1 a.2)=true := by
    obtain ⟨u,mu,ma⟩ := List.mem_flatMap.mp m
    rcases paid.from_either mu with main|backup
    · obtain ⟨j,eq⟩ := (settledProgram T t scale protect r run reach empty gfar home rad false).slot_color st σ u main a ma
      refine nonterm _ _ eq ?_
      change (settledMenu T t scale protect r run reach empty gfar home rad u.1 false).slot j≠1
      rw [(settled_menu_inks T t scale protect r run reach empty gfar home rad u.1 false).1]
      decide
    · obtain ⟨j,eq⟩ := (settledProgram T t scale protect r run reach empty gfar home rad true).slot_color st σ u backup a ma
      refine nonterm _ _ eq ?_
      change (settledMenu T t scale protect r run reach empty gfar home rad u.1 true).slot j≠1
      rw [(settled_menu_inks T t scale protect r run reach empty gfar home rad u.1 true).1]
      decide
  refine ⟨X.cropped_only_prepaint_damage pin k bk P latest good (reach.length_done run).2 (R.pay paid.paid)
    (fun e m=>spentEdge e ((R.rows_edges paid.paid.choices).mem_iff.mp m))
    (fun a m=>spentSlot a ((R.rows_slots paid.paid.choices).mem_iff.mp m)),rfl,rfl⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion
