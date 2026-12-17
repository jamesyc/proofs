module
public import BHPT.TerminalNativePinStart
public import BHPT.AtomBulkFinishBanked

@[expose] public section

/-! # No signed correction is posted to the old skeleton

The true exceptional primary surcharge already pays those roles.
They appear in the base ticket and in the exceptional invoice, but
not a second time as a random signed source correction.
-/

namespace BHPT.AtomPrep.AtomDecomposition
open PinMerge Nibble Coins Decomp
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}

theorem Expansion.primary_is_exceptional {i : Fin g} {a : Fin D.jobs.length}
    (hit : D.here i a) {x : Fin (F i).order}
    (m : x∈R.roster i .primary [] a) (hx : x∈(D i).exceptions) :
    R.ExceptionalPrimary a := by
  unfold here at hit
  subst i
  rw [R.roster_here,R.primary_iff] at m
  exact ⟨x,m,hx⟩

theorem retained_nonhubs_exceptional
    (sk : ∀ i,(D i).skeleton=(U i).skeleton)
    (hu : ∀ i,(D i).hubs=(U i).hubs) (i : Fin g) :
    (U i).nonhubIDs⊆(D i).exceptions := by
  intro x hx
  unfold AnchorTopology.exceptions
  apply List.mem_append_left
  simpa only [sk i,hu i,AnchorTopology.nonhubIDs] using hx

end BHPT.AtomPrep.AtomDecomposition

namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary AtomDecomposition Decomp
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {B : BulkBoard R v c} {i : Fin g} (T : BulkReport B i)

theorem exceptional_correction_zero {a : Fin D.jobs.length} (bad : R.ExceptionalPrimary a)
    (x : B.Idx a) (y : Fin v) :
    T.correction a x y=0 := by
  rw [correction,BulkDemand.increment,ite_eq_right (fun good=>good.1.1 bad),Rat.mul_zero]

/-- Every exceptional primary's outgoing signed source score is identically
zero, on every colour tape and every completed board. -/
theorem exceptional_post_zero {x : Fin (F i).order} (bad : x∈(D i).exceptions)
    (y : Fin v) : T.post x y=0 := by
  classical
  unfold post Expansion.sitePost
  rw [R.post_at]
  have term (a : Fin D.jobs.length) (ma : a∈D.atGuest i) :
      ((R.roster i .primary [] a).map fun t =>
        if decide (x=t) then R.period B.label B.slots B.edges i T.payload a t y else 0).sum=0 := by
    have h (t : Fin (F i).order) (mt : t∈R.roster i .primary [] a) :
        (if decide (x=t) then R.period B.label B.slots B.edges i T.payload a t y else 0)=0 := by
      by_cases ht : x=t
      · subst t
        simp only [decide_true,ite_true]
        have q := R.primary_is_exceptional (mem_vertices.mp ma) mt bad
        unfold Expansion.period AtomTemplate.siteSum
        change ((List.finRange _).map fun j => T.correction a j y).sum=0
        simp only [T.exceptional_correction_zero q,rat_sum_const,Rat.mul_zero]
      · simp [ht]
    rw [List.map_congr_left h,rat_sum_const,Rat.mul_zero]
  rw [List.map_congr_left term,rat_sum_const,Rat.mul_zero]

/-- The genuine original nonhub-skeleton sum is zero, rather than
merely small on some additional sampled catalogue. -/
theorem skeleton_score_zero (X : U.Scaffold v)
    (nonhub : ∀ j,(U j).nonhubIDs⊆(D j).exceptions) (n : Nat) :
    X.skelScore (T.scaledRow n)=0 := by
  unfold Scaffold.skelScore
  have item (a : FamilyAnchorSite F) (m : a∈U.nonhubSites) :
      T.scaledRow n a.1 a.2 (X.label a.1 a.2)=0 := by
    obtain ⟨j,x⟩ := a
    have hx := U.nonhub_sites_mem.mp m
    change x∈(U j).nonhubIDs at hx
    by_cases hi : j=i
    · subst j
      rw [T.own_rate]
      change (n:Rat)⁻¹*T.post x (X.label i x)=0
      rw [T.exceptional_post_zero (nonhub _ hx),Rat.mul_zero]
    · exact congrFun (T.other_rate n hi x) _
  rw [List.map_congr_left item,rat_sum_const,Rat.mul_zero]

end BHPT.AtomPrep.PinMerge.BulkReport

namespace BHPT.AtomPrep.Decomp.Stage
open AtomDecomposition PinMerge Nibble
variable {v g K w l c : Nat} {F : Family g}
    (S : Stage F K w l v) (C : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result C).Expansion} {B : BulkBoard R v c} {i : Fin g}

/-- The actual late leaf crop changes neither old list; hence no
external skeleton error input is needed by the bulk slot ledger. -/
theorem cropped_skeleton_score_zero (T : BulkReport B i) (n : Nat) :
    X.skelScore (T.scaledRow n)=0 :=
  T.skeleton_score_zero X (retained_nonhubs_exceptional (fun _=>rfl) (fun _=>rfl)) n

theorem cropped_skeleton_score_banked (T : BulkReport B i) (n : Nat) :
    Box (X.skelScore (T.scaledRow n)) 0 := by
  rw [S.cropped_skeleton_score_zero C X T n]
  exact ⟨by rw [Rat.neg_zero]; exact Rat.le_refl,Rat.le_refl⟩


variable {Y : List (Fin v)} {r k : Nat} {L L' : Fin g→Nat} {z cap : Rat}

/-- The actual native cropped report now needs only the signed paid
pin and new-anchor checks. An old-skeleton alarm is not a hypothesis.
This leaves the original exceptional-role surcharge unchanged. -/
theorem cropped_signed_assembly (T : BulkReport B i)
    (O : ActualHubAllocation X.hub (X.actualPinPool Y r))
    (ready : S.uncut.Ready L' w v k z cap) (cost : (S.result C).Costed w v L)
    (bound : T.peak≤cap) (keep : X.extendsOld O B.label)
    {p n : Rat} (pin : Box (X.paidScore O (T.scaledRow v)) p)
    (later : Box (Scaffold.newScore S.uncut (T.scaledRow v) B.label) n) :
    Box ((v:Rat)⁻¹*T.delivered) (p+n) := by
  simpa only [Rat.zero_add] using
    T.assembled X O ready cost (S.recrop C) bound keep
      (S.cropped_skeleton_score_banked C X T v) pin later

end BHPT.AtomPrep.Decomp.Stage
