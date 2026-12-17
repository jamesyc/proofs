module
public import BHPT.SolNativeOrdinaryPay
public import BHPT.SolWeightedTerminalRegistry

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

variable {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)

local notation "S" => settledProgram T t scale protect r run reach empty gfar home rad false
local notation "auxS" => settledProgram T t scale protect r run reach empty gfar home rad true
local notation "board" => provisionalPressureBoard T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win
local notation "tests" => settledWeightedWatches T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1
local notation "marks" k => settledMarkedWatches T t scale protect r run reach empty gfar home rad
  cost D₀ b α α1 rate cap thin st σ δ e ε μ win k

set_option maxHeartbeats 1550000 in
theorem settled_pay_terminal (keep : BulkKeep v g) {pair hostCap load : Nat}
    (ready : P.ShortReady X.hub r pair hostCap load) (nonhub : D.NonhubCap pair)
    (sparse : pair*v.log2^3≤v) (guests : g≤2*v) (v4 : 4≤v)
    (G h n' ℓ : Nat) (μ' η : Rat) (meterSize : (K+1:Nat)≤μ') (η0 : 0<η)
    (large : bulkPaidCutoff K 5 4 G h α C.jointFloor ε μ μ' η≤v)
    (sizes : BulkSizes v G h D₀ (b+2*(D₀+1)^r) r n' ℓ)
    (admit : ∀ a aux,(settledMenu T t scale protect r run reach empty gfar home rad a aux).LocalAdmitted st σ)
    (slots : ∀ i y,((List.finRange D.jobs.length).map fun a => ((S).menu a).atSlot st σ i y).sum≤1)
    (physical : ∀ f,((List.finRange D.jobs.length).map fun a => ((S).menu a).atPhysical st σ f).sum≤1) :
    ∃ H : State (atomChoiceHypergraph ((S).live st σ)),
    ∃ paid : BulkReceipt ((S).live st σ) ((auxS).live st σ) H
      (PinColor.copiesAt v (bulkHostFraction K (bulkPointConstant K (α^K) C.jointFloor) μ μ' η)),
      (∀ W∈tests,Box (W.cost paid.paid.choices-W.mean ((S).live st σ) ((S).normalized st σ)) (η*(v:Rat))) ∧
      (∀ W∈(marks keep),Box (W.cost paid.paid.choices-W.mean ((S).live st σ) ((S).normalized st σ)) (η*(v:Rat))) ∧
      (∀ y,Box ((count (paid.paid.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat)-
        (((board).contacts y:Rat)+(BulkProgram.ordinaryDegreeWatch (board).job y).mean
          ((board).program.live st σ) ((board).program.normalized st σ))) (η*(v:Rat))) := by
  have μ1 : 1≤μ' := Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.succ_pos K)) meterSize
  have meter := settled_weighted_watch_meter T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1 μ' μ1
  have lim := settled_weighted_watch_count T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win a0 a1
  have many : (tests).length+v*v≤v^3 := by
    have one := Nat.mul_le_mul_right v guests
    have two := Nat.mul_le_mul_right (v*v) v4
    rw [Nat.mul_assoc] at one
    rw [show v^3=v*(v*v) by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]]
    omega
  obtain ⟨H,paid,meas,degree⟩ := settled_pay_marked T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win keep ready nonhub sparse guests G h n' ℓ 3 μ' η meterSize
    η0 (by omega) (by decide) large sizes tests meter many admit slots physical
  exact ⟨H,paid,fun W mem=>meas W (List.mem_append_left _ mem),
    fun W mem=>meas W (List.mem_append_right _ mem),degree⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion
