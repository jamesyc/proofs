module
public import BHPT.AtomBulkFinishDoorBoard
public import BHPT.AtomBulkFinishSpurSingle
public import BHPT.AtomBulkFinishAccess

@[expose] public section

/-! The marked P2 count is on the actually used, spur-aware atom
program. Nonadmitted marks are counted explicitly, not hidden in
an ideal marked marginal. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion}
    (B : BulkBoard R v c) (M : B.Changes)

def tagged (a : Fin D.jobs.length) (x : Fin (B.job a).free) : Bool :=
  (M a).marked x.val

noncomputable def passed (a : Fin D.jobs.length) (x : Fin (B.job a).free)
    (y : Fin v) : Bool :=
  B.tagged M a x && ((B.cell a).ground.exclusions (B.job a)).pass [y]

noncomputable def markedLive (i : Fin g) (y : Fin v) : Rat :=
  B.total i fun a x=>indicator (B.tagged M a x)*
    ((B.policyAt M false).menu a).role B.status B.tape x y

noncomputable def markedNominal (i : Fin g) : Rat :=
  B.total i fun a x=>indicator (B.tagged M a x)

noncomputable def markedAllowed (i : Fin g) (y : Fin v) : Rat :=
  B.total i fun a x=>indicator (B.passed M a x y)

noncomputable def markedOmitted (i : Fin g) (y : Fin v) : Rat :=
  B.total i fun a x=>indicator (B.tagged M a x && !(B.passed M a x y))

theorem marked_tally (i : Fin g) (y : Fin v) :
    B.markedNominal M i=B.markedAllowed M i y+B.markedOmitted M i y := by
  have e (a : Fin D.jobs.length) (x : Fin (B.job a).free) :
      indicator (B.tagged M a x)=indicator (B.passed M a x y)+
        indicator (B.tagged M a x && !(B.passed M a x y)) := by
    unfold passed
    cases B.tagged M a x <;> cases ((B.cell a).ground.exclusions (B.job a)).pass [y] <;> simp [indicator,Rat.zero_add,Rat.add_zero]
  unfold markedNominal markedAllowed markedOmitted
  rw [←B.add]
  exact congrArg (B.total i) (funext (fun a=>funext (e a)))

theorem marked_fractional_census (live : B.Current M)
    (loose : ∀ a,(B.cell a).Loose (M a)) (i : Fin g) (y : Fin v) :
    Box ((v:Rat)*B.markedLive M i y-
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*B.markedAllowed M i y)
      (roleError K B.amp B.floor B.δ B.error B.ε B.μ*B.markedNominal M i) := by
  let E := roleError K B.amp B.floor B.δ B.error B.ε B.μ
  let c := slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y
  let aterm (a : Fin D.jobs.length) (x : Fin (B.job a).free) :=
    indicator (B.tagged M a x)*
    ((B.policyAt M false).menu a).role B.status B.tape x y
  let adm (a : Fin D.jobs.length) (x : Fin (B.job a).free) :=
    indicator (B.passed M a x y)
  let pt (a : Fin D.jobs.length) (x : Fin (B.job a).free) :=
    (v:Rat)*aterm a x-c*adm a x
  let fee (a : Fin D.jobs.length) (x : Fin (B.job a).free) := E*indicator (B.tagged M a x)
  have h (a : Fin D.jobs.length) (ha : a∈D.atGuest i) (x : Fin (B.job a).free) : Box (pt a x) (fee a x) := by
    have guest : (B.job a).guest=i := B.here ha
    cases b : B.tagged M a x
    · simp only [pt,fee,aterm,adm,passed,b,Bool.false_and,indicator,Bool.false_eq_true,ite_false,Rat.zero_mul,Rat.mul_zero,Rat.sub_self]
      exact ⟨by decide,by decide⟩
    · have m : (M a).marked x.val=true := b
      have sign := (B.cell a).marked_one (M a) (loose a) B.window (live a) B.rate x y m
      change Box ((v:Rat)*((B.policyAt M false).menu a).role B.status B.tape x y -
        (if ((B.cell a).ground.exclusions (B.job a)).pass [y] then
         slotFactor B.paint B.status B.tape B.ink.ordinarySlot (B.job a).guest y else 0)) E at sign
      rw [guest] at sign
      cases z : ((B.cell a).ground.exclusions (B.job a)).pass [y] <;>
        simpa only [pt,fee,aterm,adm,passed,b,z,Bool.true_and,indicator,Bool.false_eq_true,
          ite_true,ite_false,Rat.one_mul,Rat.mul_one,Rat.mul_zero,c] using sign
  have j := sum_box (D.atGuest i)
    (fun a => ((List.finRange (B.job a).free).map (pt a)).sum)
    (fun a => ((List.finRange (B.job a).free).map (fee a)).sum)
    (fun a ha => sum_box _ _ _ (fun x _=>h a ha x))
  change Box (B.total i pt) (B.total i fee) at j
  dsimp only [pt,fee] at j
  rw [B.sub,B.scalar,B.scalar,B.scalar] at j
  exact j

theorem marked_live_observed (i : Fin g) (y : Fin v) :
    B.markedLive M i y=(B.policyAt M false).observed B.status B.tape
      (markedSlot (B.tagged M) i y) := by
  rw [markedLive,B.all_total,(B.policyAt M false).marked_ledger]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : (B.job a).guest=i
  · cases B.tagged M a x <;> simp [h,indicator,Rat.zero_mul,Rat.one_mul]
  · simp [h]

theorem marked_live_nominal (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (i : Fin g) (y : Fin v) :
    let c := slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y
    Box ((v:Rat)*(B.policyAt M false).observed B.status B.tape (markedSlot (B.tagged M) i y) -
      c*B.markedNominal M i)
      (roleError K B.amp B.floor B.δ B.error B.ε B.μ*B.markedNominal M i+
      c.abs*B.markedOmitted M i y) := by
  let c := slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y
  have h := B.marked_fractional_census M live loose i y
  rw [B.marked_live_observed] at h
  have lost : Box (-(c*B.markedOmitted M i y)) (c.abs*B.markedOmitted M i y) := by
    have e : 0≤B.markedOmitted M i y := by
      unfold markedOmitted total
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro x _
      change 0≤indicator (B.tagged M a x && !(B.passed M a x y))
      unfold indicator
      split <;> decide
    exact ((Box.abs_self c).mul ⟨by grind,Rat.le_refl⟩).neg
  have out := h.add lost
  let z := (v:Rat)*(B.policyAt M false).observed B.status B.tape (markedSlot (B.tagged M) i y)
  have e : z-c*B.markedAllowed M i y+ -(c*B.markedOmitted M i y)=z-c*B.markedNominal M i := by
    rw [B.marked_tally M i y]
    grind
  change Box (z-c*B.markedAllowed M i y+ -(c*B.markedOmitted M i y)) _ at out
  rw [e] at out
  exact out

end BHPT.AtomPrep.PinMerge.BulkBoard
