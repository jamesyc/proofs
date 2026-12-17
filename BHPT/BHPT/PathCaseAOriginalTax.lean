module
public import BHPT.PathCaseAOriginalReached
public import BHPT.PhysicalChargeStrict

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition
variable {v g K w l : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v)

theorem path_tax_inventory (few : g≤2*v) (w0 : 0<w) (l0 : 0<l) :
    S.D.mass (taxWeight S.D w)≤2*v*v := by
  have row (i : Fin g) : ((S.D i).anchors.map (taxWeight S.D w i)).sum≤v := by
    apply Nat.le_trans (tax_amount S.sound i)
    have h := (Nat.le_div_iff_mul_le
      (Nat.mul_pos (Nat.mul_pos (by decide : 0<8) w0) l0)).mp (S.path_run_fresh_width w0 l0 i)
    rw [Nat.mul_comm] at h
    rw [←Nat.mul_assoc]
    apply Nat.le_trans _ h
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega : w*5≤8*w) (Nat.le_mul_of_pos_right _ l0))
  unfold mass
  apply Nat.le_trans (series_le _ (fun _=>v) row)
  rw [series_flat]
  exact Nat.mul_le_mul_right _ few

theorem path_tax_width (big : 16≤v.log2) (sc : AnchorScale w K v)
    (cheap : w≤(max 2 v.log2)^2) (i) (x) (m : x∈(S.D i).newOrder) :
    taxWeight S.D w i x≤taxWidth v := by
  have d0 := (degree_load_bits big).1
  have h : loadBits v≤(max 2 v.log2)^2 := by
    unfold loadBits
    rw [Nat.max_eq_right (by omega : 2≤v.log2),Nat.pow_two]
    have z := Nat.mul_le_mul_right v.log2 (by omega : 2≤v.log2)
    omega
  have a : w*loadBits v≤(max 2 v.log2)^4 :=
    (show (max 2 v.log2)^2*(max 2 v.log2)^2=(max 2 v.log2)^4 by
      rw [←Nat.pow_add]) ▸ Nat.mul_le_mul cheap h
  have h' := Nat.mul_le_mul_left w (S.path_run_anchor_charge i x m)
  have cap : topCut w K v+1≤2*topCut w K v := by
    have g := sc.room
    have t : 0<topCut w K v := Nat.mul_pos (by omega : 0<baseCut w K v) (Nat.pow_pos (by decide))
    omega
  apply Nat.le_trans h' (Nat.le_trans _ (Nat.le_succ _))
  apply (Nat.le_div_iff_mul_le d0).mpr
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap))
  rw [show w*(2*topCut w K v)*loadBits v=topCut w K v*(2*(w*loadBits v)) by ac_rfl]
  apply Nat.le_trans _ sc.sparse
  apply Nat.mul_le_mul_left
  rw [logPower,show 10=6+4 from rfl,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_self_pow (by decide) _)) a

section OnRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {A Y : NativeAnchorState S.D v O E} {todo : List (Fin g)} {p : Rat}
    (R : NativeAnchorRun S.sound p A todo) (bal : A.cur.todoBalance todo)
    {b : Nat} (terms : DegreeTerms S.D v b p)
    (few : g≤2*v) (w0 : 0<w) (l0 : 0<l) (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2)

noncomputable def pathTaxMenu : List R.Alarm :=
  R.taxMenu bal terms (taxWeight S.D w)
    (S.path_tax_width terms.large sc cheap) (S.path_tax_inventory few w0 l0)

theorem path_tax_menu_cost :
    ((S.pathTaxMenu R bal terms few w0 l0 sc cheap).map Alarm.cost).sum<1/16 :=
  R.tax_menu_cost bal terms (taxWeight S.D w)
    (S.path_tax_width terms.large sc cheap) (S.path_tax_inventory few w0 l0)

/-- All saturated-name stops are ruled out on the same selected
original anchor trace by enrolling its genuine weighted charge test. -/
theorem path_tax_no_full_hosts
    (initial : ∀ y,w*labelMultiplicity A.cur.S.charges y≤(8+loadMultiple b)*v)
    (exactStart : A.cur.exactCharges)
    (solvent : (8+loadMultiple b)*v+taxLimit v b≤w*Y.cur.S.hostCap)
    (exactEnd : Y.cur.exactCharges) {tr : Trace v}
    (pass : ∀ a∈S.pathTaxMenu R bal terms few w0 l0 sc cheap,a.fail Y tr=false) :
    ∀ y,labelMultiplicity Y.cur.S.charges y<Y.cur.S.hostCap := by
  intro y
  have h := R.tax_menu_pass bal terms (taxWeight S.D w)
    (S.path_tax_width terms.large sc cheap) (S.path_tax_inventory few w0 l0) pass y
  rw [tax_measured Y.cur exactEnd,tax_measured A.cur exactStart] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h
    (Nat.le_trans (Nat.add_le_add_right (initial y) _) solvent))

end OnRun
end BHPT.AtomPrep.Parity.Program
