module
public import BHPT.PhysicalPinLedger

@[expose] public section

/-! The static anchor chart is the true anchor stock with the immutable
scaffold and guest slot balls masked off. Its edge tests are open off the old forbidden palette. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

noncomputable def guestOpen (Y : U.Scaffold v) (i : Fin g) (y : Fin v) : Bool :=
  decide (y∉bulkBallHosts (rosterHome Y.hub) Y.bound.radius (.inr i))

noncomputable def actualAnchor :=
  (T.colors.anchorPaint t scale protect (guestOpen X) (fun _=>true)
    (J.law none).first).blockSkeleton X.occupied X.skeletonEdges

theorem actual_anchor_far {d : Nat} (rad : d≤X.bound.radius)
    (i : Fin g) (y : Fin v)
    (active : (T.actualAnchor t scale protect).staticSlot i y=true) :
    ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl y) := by
  have clear : y∉bulkBallHosts (rosterHome X.hub) X.bound.radius (.inr i) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp active).1
  exact fun near=>clear (in_bulk_ball.mpr (radius_widen rad near))

theorem actual_anchor_slot_loss (i : Fin g) :
    anchorReject ((T.actualAnchor t scale protect).staticSlot i)≤
      (X.occupied i).length+(X.bound.fixedDegree+1)^X.bound.radius := by
  apply Nat.le_trans _ (Nat.add_le_add_left (bulk_ball_cap _ _ X.bound.fixedRoom (.inr i)) _)
  rw [←List.length_append]
  unfold anchorReject
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro y m
  have dead := (List.mem_filter.mp m).2
  by_cases used : y∈X.occupied i
  · exact List.mem_append_left _ used
  apply List.mem_append_right
  apply Classical.byContradiction
  intro miss
  simp [actualAnchor,NativeAnchorPaint.blockSkeleton,SColorTargets.anchorPaint,guestOpen,miss,used] at dead

theorem actual_anchor_active (r : Nat) (x y : Fin v)
    (live : y∉(X.scaffoldPalette.ground X.hub r).banned (.inl x)) :
    (T.actualAnchor t scale protect).queryEdge x y=true := by
  have xy : x≠y := by
    rintro rfl
    exact live ((X.scaffoldPalette.ground X.hub r).inside _ _ (radius_self _ _ _))
  have clear : Edge.ofDistinct x y xy ∉ X.skeletonEdges := by
    intro m
    have h := X.edge_in_scaffold_palette _ m
    apply live
    apply List.mem_append_right
    unfold Edge.low Edge.high Edge.ofDistinct at h
    split at h
    · exact h
    · exact X.scaffoldPalette.symmetric x y h
  change (if e : x≠y then true && decide (Edge.ofDistinct x y e ∉ X.skeletonEdges) else false)=true
  rw [dite_eq_left xy,decide_eq_true clear]
  rfl

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample BulkSnapshot NativeAnchorRun
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

theorem actual_prices {L : Fin g→Nat} (cost : D.Costed w v L)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)
    {s κ a : Rat}
    (snapshot : BulkSnapshot (T.colors.bulkPaint t scale protect) (T.actualAnchor t scale protect)
      SColorScale.ink.ordinaryEdge s κ a) {k j m d : Nat} {u : Fin v}
    (seen : snapshot.Heard (hubIncidence (rosterHome X.hub)) k u
      (J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap) K α δ e st σ)
    (slot : ∀ i,anchorReject ((T.actualAnchor t scale protect).staticSlot i)≤j)
    (edge : ∀ x,anchorReject ((T.actualAnchor t scale protect).queryEdge x)≤m)
    {β : Rat} (fee : threeError v κ δ e j m≤β)
    (middle : rowLoss v d κ β≤(v:Rat)/2) (i : Fin g) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    H.AllRows (T.actualAnchor t scale protect) k d i p
      (BulkBoard.quoteCost v κ α δ e d j m ((D₀+1)^r+(b+2*(D₀+1)^r)) p) := by
  intro H
  have eq := settled_pinSeed_eq T t scale protect r run reached empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  have listed (a : Fin D.jobs.length) :
      (⟨(H.cell a).source,(H.cell a).trials⟩ : BulkWriter v H.p)∈
        J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap :=
    J.book.writer_mem J.v0 J.b0 J.b1 J.m1 J.k0 J.gap (R.pinType X a)
      (congrFun (congrArg (fun S : BulkSeed R v 5 => S.law) eq) a) _
  have sparse : H.Sparse := fun x => Nat.le_trans (thin x) (Nat.le_add_right _ _)
  have mon : fullError v κ δ e j m≤threeError v κ δ e j m := by
    exact rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
        (show j+2*m≤j+3*m by omega)) snapshot.rate.C0)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))))
  refine H.full_prices (H:=snapshot) seen (J.law none).first_sum listed
    (T.actual_anchor_active t scale protect r) (slot i) edge (fun x=>H.ball sparse (.inl x)) ?_
  exact Rat.le_trans (rat_add_le (Rat.mul_le_mul_of_nonneg_right
    (Rat.le_trans mon fee) Rat.natCast_nonneg) Rat.le_refl) middle

end BHPT.AtomPrep.AtomDecomposition.Expansion
