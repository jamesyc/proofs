module
public import BHPT.AtomOldPinProtected
public import BHPT.AtomAnchorProtected
public import BHPT.PathCaseAScopedExterior
public import BHPT.PathCaseAPreRawRoster
public import BHPT.PathCaseAShieldedReceipt

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge Coins Nibble BHPT.PathCase BHPT.SmallCore AtomDecomposition.Trim
variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (A : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (O : ActualHubAllocation A.hub (A.actualPinPool Z r))


structure Prepaint (I : U.Installed v) (k : NativePort v g→Bool) : Prop where
  old : ∀ e∈I.receipts.map AtomPriorReceipt.paid, k (physicalPort e)=false → e∈A.skeletonEdges
  visits : ∀ i x, x∈(U i).anchors→k (guestSlotPort i (I.label i x))=false→I.label i x∈A.occupied i

theorem prepaint_provenance (k : NativePort v g→Bool) (pins : O.Kept k)
    (X : FamilyAnchorState.NativeAnchorState U v (A.oldSlots O) (A.oldEdges O))
    (new : FamilyAnchorState.KeepsNew k X) (good : U.Sound) (done : X.cur.done) :
    A.Prepaint (X.install good done) k := by
  let I := X.install good done
  constructor
  · intro e em prot
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp em
    change a∈I.receipts at m
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    have h := I.reserved _ (U.mem_prior.mp p.property) _ (I.receipt_exact p)
    change decide ((I.receipt p).paid∉A.oldEdges O++X.cur.S.liveDirect)=false at h
    have l : (I.receipt p).paid∈A.oldEdges O++X.cur.S.liveDirect := by
      simpa only [decide_eq_false_iff_not,Decidable.not_not] using h
    change (I.receipt p).paid∈(A.skeletonEdges++O.physicalEdges)++X.cur.S.liveDirect at l
    rcases List.mem_append.mp l with pre|now
    · rcases List.mem_append.mp pre with skeleton|pin
      · exact skeleton
      · have yes := pins.edges _ pin
        rw [prot] at yes
        cases yes
    · have yes := new.edges _ now
      rw [prot] at yes
      cases yes
  · intro i x old prot
    have h := old
    have m := X.cur.label_in_book i x ((X.cur.full_placed done i).symm ▸ h)
    change X.cur.label i x∈(A.occupied i++O.paidSites i)++X.cur.S.newSlots i at m
    change k (guestSlotPort i (X.cur.label i x))=false at prot
    change X.cur.label i x∈A.occupied i
    rcases List.mem_append.mp m with previous|now
    · rcases List.mem_append.mp previous with initial|inc
      · exact initial
      · have yes := pins.slots i _ inc
        rw [prot] at yes
        cases yes
    · have yes := new.slots i _ now
      rw [prot] at yes
      cases yes

variable {I : U.Installed v} {k : NativePort v g→Bool}
  (D : A.Prepaint I k) (ω : RawThin.Address v g→Bool) (sel : RawThin.realKeep ω=k)
include D sel
theorem prepaint_row (i : Fin g) :
    edits (List.finRange v) (rawAllowed (RawThin.raw ω) i)
      (fun x => rawAllowed (RawThin.raw ω) i x && allowOutsideAnchors I i x)≤(A.occupied i).length := by
  apply edits_charge (List.nodup_finRange v)
  intro x _ h
  by_cases m : x∈anchorSites I i
  · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp m
    apply D.visits i j mem
    rw [←sel]
    apply RawThin.slot_real
    cases ht : rawAllowed (RawThin.raw ω) i (I.label i j) <;> simp [ht] at *
  · exact False.elim (h (by simp [allowOutsideAnchors,m]))

theorem prepaint_col (x : Fin v) :
    edits (List.finRange g) (fun i => rawAllowed (RawThin.raw ω) i x)
      (fun i => rawAllowed (RawThin.raw ω) i x && allowOutsideAnchors I i x)≤A.columnCap := by
  refine Nat.le_trans (edits_charge (List.nodup_finRange g) _ _ ?_) (A.occupied_at x)
  intro i _ h
  refine List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ?_⟩
  by_cases m : x∈anchorSites I i
  · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp m
    apply D.visits i j mem
    rw [←sel]
    apply RawThin.slot_real
    cases ht : rawAllowed (RawThin.raw ω) i (I.label i j) <;> simp [ht] at *
  · exact False.elim (h (by simp [allowOutsideAnchors,m]))

theorem prepaint_physical (C : U.Trim) (P : PaidOrdinaryAtoms (C.templates I))
    (kept : ∀ e∈P.choices.flatMap AtomChoice.edges,RawThin.realKeep ω (physicalPort e)=true)
    (x : Fin v) : edgeIncidence x (Remove (rawGraph (RawThin.raw ω)) (C.residual I P))≤
      edgeIncidence x A.skeletonEdges := by
  simp only [edgeIncidence]
  have nd : (Remove (rawGraph (RawThin.raw ω)) (C.residual I P)).Nodup :=
    Hall.without_nodup (rawGraph (RawThin.raw ω)).nodup
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro e he
  have m := (List.mem_filter.mp he).1
  refine List.mem_filter.mpr ⟨D.old e (C.lost_raw_edges I P ω kept m) ?_,(List.mem_filter.mp he).2⟩
  have r : RawThin.raw ω (.inl e)=true := (List.mem_filter.mp (Hall.mem_without.mp m).1).2
  rw [RawThin.physical_real,sel] at r
  simpa using r

end BHPT.AtomPrep.AtomDecomposition.Scaffold

set_option Elab.async false
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PathCase StageG PinMerge BHPT.SmallCore AtomDecomposition.Trim
variable {g K w l b c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
    (M : B.Changes)
variable {keep : NativePort (hostOrder b) g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
variable (scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
  (R.table I.label I.slotOK I.edgeOK)) (Q : B.Built M keep tests η)
local notation "N" => hostOrder b
local notation "D" => S.trim C high ok
local notation "G" => S.exterior_from_scoped C high ok I B M scope Q
local notation "Y" => R.pay (scope.paid Q.paid Q.purchased)
variable {L : LeafRoster (hostOrder b) g} {excluded : Fin (hostOrder b)→Fin (hostOrder b)→Bool}
  {Z : List (RawQuery (hostOrder b) g)} {P : BulkPaint (hostOrder b) g c} {X : List (RawThin.P3Read (hostOrder b) g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} (H : RawThin.P3Outer L excluded Z P X δ p ρ s keep)

set_option maxHeartbeats 1200000 in
theorem protected_scoped_masks (T : S.D.Scaffold N) (own : T.Prepaint I keep)
    (v0 : 0<N) (queries : ∀ i,RawQuery.neighbors (RawStar.room i [] List.nodup_nil)∈Z)
    (goal : Fin g→Nat) (minStock rowCap colCap guardRow : Nat)
    (guardR : ∀ i,(T.occupied i).length≤guardRow)
    (low : ∀ i,minStock≤goal i)
    (lower : ∀ i,((goal i+guardRow:Nat):Rat)≤(s i-δ)*(N:Rat))
    (upper : ∀ i,(s i+δ)*(N:Rat)≤((goal i+rowCap:Nat):Rat))
    (money : g*rowCap<(minStock+1)*colCap) :
    ∃ V : W.Ports G,
      (∀ i,(List.finRange N).countP (V.ok i)=goal i) ∧
      (∀ i,edits (List.finRange N) (rawAllowed (RawThin.raw H.tape) i) (V.ok i)≤guardRow+rowCap) ∧
      (∀ x,edits (List.finRange g) (fun i => rawAllowed (RawThin.raw H.tape) i x)
          (fun i => V.ok i x)≤T.columnCap+colCap) ∧
      ∀ x,edgeIncidence x (Remove (rawGraph (RawThin.raw H.tape)) (G).residual)≤
        edgeIncidence x T.skeletonEdges := by
  obtain ⟨free,exact,source,row,col⟩ := H.trim_actual_A v0 queries goal minStock rowCap colCap
    guardRow T.columnCap (allowOutsideAnchors I)
    (fun i => Nat.le_trans (T.prepaint_row own H.tape H.selected i) (guardR i))
    (T.prepaint_col own H.tape H.selected)
    low lower upper money
  have slots := (D).allowed_ordinary I Y H.tape (by
    intro z hz
    rw [H.selected]
    apply Q.slots
    rw [←scope.paid_slots Q.paid Q.purchased]
    exact (R.rows_slots _).mem_iff.mp hz)
  refine ⟨⟨free,?_⟩,exact,row,col,?_⟩
  · intro i x hx y hy eq
    subst x
    have m := Bool.and_eq_true_iff.mpr (source i _ hx)
    exact Bool.false_ne_true ((slots i y hy).symm.trans m)
  · intro x
    apply T.prepaint_physical own H.tape H.selected (D) Y _ x
    intro e he
    rw [H.selected]
    apply Q.edges
    rw [←scope.paid_edges Q.paid Q.purchased]
    exact (R.rows_edges _).mem_iff.mp he

theorem scoped_roster (T : S.D.Scaffold N)
    (fixed : ∀ i x, x∈(S.D i).skeleton→I.label i x=T.label i x)
    (V : W.Ports G) : W.roster G V=S.rawSkeletonRoster T V.ok := by
  rw [←S.raw_skeleton_roster_agrees T I fixed]
  exact S.exact_predraw_roster I C high ok Y V

end BHPT.AtomPrep.Parity.Program
