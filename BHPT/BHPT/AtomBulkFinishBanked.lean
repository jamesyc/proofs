module
public import BHPT.AtomBulkFinishRecord
public import BHPT.AtomBulkFinishSlice

@[expose] public section

/-! # Remove the paid correction from an actual edge or slot

A zero external multiplier needs no calibrated role. Also a completely
empty account needs no price bound on its outside multiplier. These cases
occur at forbidden addresses, one-vertex jobs and masked edge charges.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c}
variable {r d pair cap b : Nat} {P : NativeAnchorPaint v g c}

namespace BulkReport
variable (T : BulkReport B i)

noncomputable def fee (ε : Rat) : Rat := T.height*((v:Rat)*ε)

def Banked (ε : Rat) : Prop := Box (T.factor*T.delivered) (T.fee ε)

theorem fee_nonneg {ε : Rat} (sign : 0≤ε) : 0≤T.fee ε :=
  Rat.mul_nonneg T.pos (Rat.mul_nonneg Rat.natCast_nonneg sign)

theorem empty_delivery (cost : D.Costed w v limit)
    (none : ¬∃ a∈D.atGuest i,∃ x,T.width a x≠0) :
    T.delivered=0 := by
  rw [T.receipt cost,BulkBoard.total]
  have h : ∀ a∈D.atGuest i,((List.finRange _).map fun x : B.Idx a =>
      T.correction a x ((B.cell a).root.start (B.cell a).trials.order_pos)).sum=0 := by
    intro a ma
    have q (x : B.Idx a) : T.weight a x=0 :=
      T.zero (Classical.byContradiction (fun ne => none ⟨a,ma,x,ne⟩))
    simp only [correction,q,Rat.zero_mul,rat_sum_const,Rat.mul_zero]
  rw [List.map_congr_left h,rat_sum_const,Rat.mul_zero]

theorem of_scaled (cost : D.Costed w v limit) (v0 : 0<v) {ε : Rat} (e0 : 0≤ε)
    (amount : T.factor≠0→Box ((v:Rat)⁻¹*T.delivered) ε) : T.Banked ε := by
  have nil : T.factor*T.delivered=0→T.Banked ε := by
    intro eq
    rw [Banked,eq]
    have h := T.fee_nonneg e0
    exact ⟨by grind,h⟩
  by_cases nz : T.factor=0
  · exact nil (by rw [nz,Rat.zero_mul])
  by_cases used : ∃ a∈D.atGuest i,∃ x,T.width a x≠0
  · obtain ⟨a,ma,x,n⟩ := used
    have h := (T.item a x).multiplier_price
    rw [T.equal a ma x n,(T.caps a x n).2] at h
    have offered : Box T.factor T.height := ⟨by have := T.pos; grind,h.2⟩
    have v1 : 0<(v:Rat) := Rat.natCast_pos.mpr v0
    have norm : Box (v:Rat) (v:Rat) := ⟨by grind,Rat.le_refl⟩
    have live := norm.mul (amount nz)
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt v1),Rat.one_mul] at live
    exact offered.mul live
  exact nil (by rw [T.empty_delivery cost used,Rat.mul_zero])

/-- Exactly the three exposures: skeleton, real pin injection, and
precommitted native monitor. New-source drift is paid only on a
nonzero item at the queried address. -/
theorem bank {e : Rat} (early : B.Earlier) (base : B.NewBase P i)
    (path : B.Rails r pair cap b d i) (quotes : B.AllRows P r d i p e)
    (names : B.label=Z.cur.label)
    (A0 : U.Scaffold v) {Y : List (Fin v)} {u : Nat}
    (J : ActualHubAllocation A0.hub (A0.actualPinPool Y u))
    (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : B.Posted P pair cap b M) (hit : M.Reaches Z tr)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (dom : D.Recrop U) (bound : T.peak≤C) (keep : A0.extendsOld J B.label)
    {s t : Rat} (sk : Box (A0.skelScore (T.scaledRow v)) s)
    (pin : Box (A0.paidScore J (T.scaledRow v)) t)
    (res : Box (T.update U M tr) err) (e0 : 0≤e) :
    T.Banked (s+t+(err+6*e)) := by
  have upper {z b : Rat} (h : Box z b) : 0≤b := by obtain ⟨_,_⟩ := h;grind
  refine T.of_scaled cost ready.pos (Rat.add_nonneg (Rat.add_nonneg (upper sk) (upper pin))
    (Rat.add_nonneg (upper res) (Rat.mul_nonneg (by decide) e0))) ?_
  intro pay
  exact T.signed_assembly A0 J M ready cost dom bound keep sk pin res
    (T.drift early pay base cost dom e0 path quotes names M bal ok hit ready)

end BulkReport
end BHPT.AtomPrep.PinMerge
