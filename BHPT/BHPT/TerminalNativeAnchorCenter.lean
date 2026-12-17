module
public import BHPT.TerminalNativeSkeletonZero
public import BHPT.AtomBulkFinishRecord

@[expose] public section

/-! # Signed common-run centered old-to-new anchor observations

This chooses an actual terminal branch of the original native run,
and not an independent draw of its conditional row expectations.
It uses the same seed as the existing pin certificates and registers
all ordinary source observations against the true chronological tariff.
-/

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : (S.result crop).Sound} {A : NativeAnchorState (S.result crop) v O E}
    (run : NativeAnchorRun good p A A.cur.todo)
    (empty : ∀ i,(A.cur.A i).1=0)

/-- Reuse the original reached chronology, including each row's actual
conditional law and pre-choice labels, for the simultaneous centered
ordinary report tests. Source convergence is measured on the same tape
as all additional alarms; no hypothesized centered forecast is needed. -/
theorem select_native_anchor_center
    (st : BulkStatus v g) (σ : BulkTape v g 5)
    {pair hostCap load : Nat} (P : NativeAnchorPaint v g 5)
    (rule : run.Consistent (fun Q=>Q.ShortReady X.hub r pair hostCap load)
      (fun Q i h row=>row.tags=(BulkSnapshot.aux P).tags st σ ∧
        row.charge=anchorCharge (S.result crop) i (((S.result crop) i).current (Q.cur.A i).1 h)))
    {L L' : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    {C₀ err ε₀ : Rat} {exp : Nat}
    (ready : S.uncut.Ready L' w v (exp+5) ε₀ C₀)
    (V : BulkSeed.Tests R v) (wide : ∀ y,(V y).length+1≤v^exp)
    (e0 : 0<err) (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (other : List run.Alarm) (room : (other.map NativeAnchorRun.Alarm.cost).sum<7/8) :
    ∃ Q hist, ∃ reached : run.Reaches Q hist,
      ∃ far : Q.cur.GuestFar, ∃ home : Q.cur.S.fixedHubs=X.hub, ∃ rad : r≤Q.cur.S.radius,
      Q.ShortReady X.hub r pair hostCap load ∧
      (∀ a∈other,a.fail Q hist=false) ∧
      ∀ (δ e ε μ : Rat)
        (win : BulkWindow (Expansion.publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
          st σ δ e ε μ),
        let H := Expansion.provisionalPressureBoard T t scale protect r run reached empty far home rad
          cost D₀ b α α1 rate cap thin st σ δ e ε μ win
        H.Posted P pair hostCap load run ∧
        (∀ i y,Box ((H.census i y _ H.plain_coeffs).update S.uncut run hist) err) ∧
        (∀ i y (q : H.Field Rat),∀ ok : H.coefficients q,q∈V y→
          Box ((H.census i y q ok).update S.uncut run hist) err) ∧
        (∀ i y z, Box ((H.inner i y z).update S.uncut run hist) err) := by
  let seed := Expansion.nativePinSeed T t scale protect r st σ
  let tests : BulkSeed.Tests R v := fun y => (fun _ _=>1)::V y
  have wf (y : Fin v) : (tests y).length≤v^exp := wide y
  have bal := A.cur.todo_balanced
  obtain ⟨Q,hist,hit,observed,rest⟩ :=
    seed.native_selection tests run bal (S.recrop crop) ready wf e0 large other room
  have facts := NativeAnchorRun.Consistent.final run rule hit
  have far := facts.2.1
  have home := facts.2.2.2.1
  have rad := Nat.le_of_eq facts.2.2.2.2.1.symm
  refine ⟨Q,hist,hit,far,home,rad,facts,rest,?_⟩
  intro δ e ε μ win H
  have eq : H.seed=seed :=
    Expansion.settled_pinSeed_eq T t scale protect r run hit empty far home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  have review : H.seed.Reviewed tests run Q hist S.uncut err C₀ :=
    (congrArg (fun S : BulkSeed R v 5=>S.Reviewed tests run Q hist _ err C₀) eq).mpr observed
  have order : ∀ i,((S.result crop) i).newOrder=(S.uncut i).newOrder := fun _=>rfl
  have post : H.Posted P pair hostCap load run := rule
  exact ⟨post,
    fun i y=>H.slot_update run review (by rfl) empty order rfl cost (S.recrop crop)
      i y H.plain_coeffs List.mem_cons_self feeOne,
    fun i y q ok m=>H.slot_update run review (by rfl) empty order rfl cost (S.recrop crop)
      i y ok (List.mem_cons_of_mem _ m) feeOne,
    fun i y z=>H.edge_update run review (by rfl) empty order rfl cost (S.recrop crop) i y z feeTwo⟩


private theorem primary_one (R : (S.result crop).Expansion) {i : Fin g}
    {a : Fin (S.result crop).jobs.length} (atGuest : (S.result crop).here i a)
    {x y : Fin (F i).order} (l : x∈R.roster i .primary [] a) (h : y∈R.roster i .primary [] a) :
    x=y := by
  unfold AtomDecomposition.here at atGuest
  subst i
  rw [R.roster_here,R.primary_iff] at l h
  obtain ⟨_,rfl⟩ := l
  obtain ⟨_,rfl⟩ := h
  rfl

/-- A new-source primary uses the literal normal law. A held hub
would name the very same primary, hence an actual old free pin,
contradicting the unchanged old/new chronology of the crop. -/
theorem native_new_primary_normal (R : (S.result crop).Expansion)
    {i : Fin g} {a : Fin (S.result crop).jobs.length} (atGuest : a∈(S.result crop).atGuest i)
    {x : Fin (F i).order} (primary : x∈R.roster i .primary [] a)
    (fresh : x∈((S.result crop) i).newOrder) :
    R.pinType X a=none := by
  apply R.none_type X
  intro h hHeld
  obtain ⟨j,hp,m⟩ := hHeld
  have guest : (S.result crop).here i a := mem_vertices.mp atGuest
  have ident : (X.pinSite h j).1=i := hp.trans guest
  have anySite : ∀ q : FamilyAnchorSite F,q.1=i →
      q.2∈R.roster q.1 .primary [] a →
      q.2∈((S.uncut) q.1).hubs.flatMap ((S.uncut) q.1).pins → False := by
    rintro ⟨i',y⟩ e take old
    change i'=i at e
    subst i'
    have eq := S.primary_one crop R guest primary take
    apply ((S.sound crop) i).new_not_old fresh
    rw [eq]
    exact List.mem_append_right _ old
  exact anySite _ ident m (X.pin_site_original h j)

variable {Q : NativeAnchorState (S.result crop) v O E} {hist : Trace v}
    (hit : run.Reaches Q hist) (far : Q.cur.GuestFar)
    (home : Q.cur.S.fixedHubs=X.hub) (rad : r≤Q.cur.S.radius)

/-- The genuine normal painted anchor law supplies NewBase for the
reached board. No premise asserts a point-law comparison separately
for each later reached atom. -/
theorem native_new_base {L : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (Expansion.publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)
    (slots : Fin g→Fin v→Bool) (edges : Edge v→Bool)
    (hosts : Fin g→List (Fin v)) (old : List (Edge v)) (i : Fin g) :
    let H := Expansion.provisionalPressureBoard T t scale protect r run hit empty far home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let P := (T.colors.anchorPaint t scale protect slots edges (J.law none).first).blockSkeleton hosts old
    H.NewBase P i := by
  intro H P a ma x primary fresh
  have eq := Expansion.settled_pinSeed_eq T t scale protect r run hit empty far home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  have source : (H.cell a).source=J.seat.law a :=
    congrFun (congrArg (fun S : BulkSeed R v 5=>S.law) eq) a
  rw [source]
  change (J.law (R.pinType X a)).first=(J.law none).first
  rw [S.native_new_primary_normal crop X R ma primary fresh]

end BHPT.AtomPrep.Decomp.Stage
