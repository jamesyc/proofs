module
public import BHPT.SolOrdinaryMarkedCatalogues
public import BHPT.TerminalOrdinaryWatched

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
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)

set_option maxHeartbeats 2500000 in
/-- Execute one ordinary matching on the installed templates. The host
degree and all actual marked witness rows are measured on that
same paid choice table; callers may append all weighted (I) watches. -/
theorem settled_pay_marked (keep : BulkKeep v g) {pair hostCap load : Nat}
    (ready : P.ShortReady X.hub r pair hostCap load) (nonhub : D.NonhubCap pair)
    (sparse : pair*v.log2^3≤v) (guests : g≤2*v)
    (G h n' ℓ power : Nat) (μ' η : Rat)
    (meterSize : (K+1:Nat)≤μ') (η0 : 0<η) (v2 : 2≤v) (power1 : 1≤power)
    (large : bulkPaidCutoff K 5 (power+1) G h α C.jointFloor ε μ μ' η≤v)
    (sizes : BulkSizes v G h D₀ (b+2*(D₀+1)^r) r n' ℓ)
    (tests : List (BulkWatch (settledTable (R:=R) run reach)))
    (meter : ∀ x∈tests,BulkMeter (settledTable (R:=R) run reach) μ' x)
    (many : tests.length+v*v≤v^power) :
    let S := settledProgram T t scale protect r run reach empty gfar home rad false
    let Aux := settledProgram T t scale protect r run reach empty gfar home rad true
    let N := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    let suite := settledMarkedWatches T t scale protect r run reach empty gfar home rad
        cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep
    (∀ a aux,(settledMenu T t scale protect r run reach empty gfar home rad a aux).LocalAdmitted st σ) →
    (∀ i y,((List.finRange D.jobs.length).map fun a => (S.menu a).atSlot st σ i y).sum≤1) →
    (∀ f,((List.finRange D.jobs.length).map fun a => (S.menu a).atPhysical st σ f).sum≤1) →
    ∃ H : State (atomChoiceHypergraph (S.live st σ)),
    ∃ paid : BulkReceipt (S.live st σ) (Aux.live st σ) H
      (PinColor.copiesAt v (bulkHostFraction K (bulkPointConstant K (α^K) C.jointFloor) μ μ' η)),
      (∀ W∈tests++suite,Box (W.cost paid.paid.choices-W.mean (S.live st σ) (S.normalized st σ)) (η*(v:Rat))) ∧
      (∀ y,Box ((count (paid.paid.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat)-
        ((N.contacts y:Rat)+(BulkProgram.ordinaryDegreeWatch N.job y).mean
          (N.program.live st σ) (N.program.normalized st σ))) (η*(v:Rat))) := by
  intro S Aux N suite admit slots physical
  let I := settledInstalled run reach
  let table := settledTable (R:=R) run reach
  have main (a : Fin D.jobs.length) :
      (S.menu a).item∈(publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin).jobs ∧
      (S.menu a).LocalAdmitted st σ := by
    exact ⟨settled_menu_registered T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin a false,admit a false⟩
  have auxiliary (a : Fin D.jobs.length) :
      (Aux.menu a).item∈(publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin).jobs ∧
      (Aux.menu a).LocalAdmitted st σ :=
    ⟨settled_menu_registered T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin a true,admit a true⟩
  have boundary : BulkBoundaryCap table pair := by
    have eq := ready.2.2.2.2.2.1
    have cap' : D.NonhubCap P.cur.S.pairCap := eq.symm ▸ nonhub
    have base := P.native_boundary good ((reach.length_done run).2) cap'
    rw [eq] at base
    refine ⟨?_,?_⟩
    · intro i x
      exact base.guest i x
    · intro x y ne
      exact base.linked x y ne
  have small : (tests++suite).length≤v^power := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (settled_marked_watch_length T t scale protect r run reach
      empty gfar home rad cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep) _) many
  have μ'1 : (1:Rat)≤μ' := by
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.succ_pos K)) meterSize
  have bound : ∀ W∈tests++suite,BulkMeter table μ' W := by
    intro W m
    rcases List.mem_append.mp m with m|m
    · exact meter W m
    · exact settled_marked_watch_meter T t scale protect r run reach empty gfar home rad
        cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep μ'1 W m
  obtain ⟨H,paid,observed,degrees⟩ := PublicBulk.pay_local_watched_degrees (A:=publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
    (F:=table) (t:=pair) large v2 power1 meterSize
    (R.rooted I.label I.slotOK I.edgeOK) (R.incident I.label I.slotOK I.edgeOK)
    sizes win.sample win.loss α1 win.static win.min μ'1 η0 win.slack S Aux
    (settledPalette T t scale protect r run reach empty gfar home rad) main auxiliary sparse guests
    (R.attached I.label I.slotOK I.edgeOK) boundary
    (fun t x=>R.reserve_degree I.label I.slotOK I.edgeOK t.1 t.2 x)
    slots physical (tests++suite) bound small
  refine ⟨H,paid,observed,?_⟩
  intro y
  have eq : N.program=S.preactivation :=
    settled_program_degree_eq T t scale protect r run reach empty gfar home rad cost
      D₀ b α α1 rate cap thin st σ δ e ε μ win
  have h := degrees y
  rw [←eq] at h
  exact h

end BHPT.AtomPrep.AtomDecomposition.Expansion
