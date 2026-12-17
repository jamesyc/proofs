module
public import BHPT.SmallCoreTerminalLayerRate

@[expose] public section

/-! Stable lower bounds for both native endpoints: only almost-even
base shares are shifted. Small asymmetric shares are never charged the
full .04 preliminary shift. -/
namespace BHPT.SmallCore.SafePairs.Shares.Choice
variable {l Q : Nat} {S : Shares l Q} (C : S.Choice)

theorem lower_final (mu : Rat) (limit : mu≤(11:Rat)/25)
    (lo : ∀ e,mu≤S.low e) (hi : ∀ e,mu≤S.high e) (e : Fin Q) :
    mu≤C.lowFinal e ∧ mu≤C.highFinal e := by
  by_cases small : S.small e=true
  · have fixed := (S.small_iff e).mp small
    unfold highFinal lowFinal
    simp only [small,ite_true]
    by_cases first : C.firstLow e=true <;> simp only [first,ite_true] <;> grind
  · unfold highFinal lowFinal
    rw [ite_eq_right small]
    exact ⟨lo e,hi e⟩

end BHPT.SmallCore.SafePairs.Shares.Choice

namespace BHPT.SmallCore.SafePairs.Native
open ComplementaryFlow

variable {l : Nat} (H : Graph l) {q : Fin H.edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1} (C : (nativeShares H q lo hi).Choice)

theorem invoice_lower (b : Nat) (mu : Rat) (limit : mu≤(11:Rat)/25)
    (low : ∀ e,mu≤q e) (high : ∀ e,mu≤1-q e)
    {e : Edge l} (em : e∈H.edges) {i : Fin l} (ep : endpoint e i) :
    (b:Rat)*mu-(1:Rat)/2≤(invoice H C b e i:Rat) := by
  let j := originalIndex H e em
  have range := C.lower_final mu limit low high j
  have rnd := C.rounded_end_errors b j
  rcases ep with rfl|rfl
  · rw [invoice_low H C b e em]
    have pp := Rat.mul_le_mul_of_nonneg_left range.1 (Rat.natCast_nonneg (a:=b))
    change (b:Rat)*mu≤(b:Rat)*C.lowFinal j at pp
    exact Rat.le_trans (by grind) rnd.1.1
  · rw [invoice_high H C b e em]
    have pp := Rat.mul_le_mul_of_nonneg_left range.2 (Rat.natCast_nonneg (a:=b))
    change (b:Rat)*mu≤(b:Rat)*C.highFinal j at pp
    exact Rat.le_trans (by grind) rnd.2.1

theorem corrected_share_lower {T : Fin l→Nat} {b u : Nat} {missing : Edge l→Nat}
    (K : CorrectedRows H T b u (invoice H C b) (debitInvoice H C missing))
    (mu eta : Rat) (limit : mu≤(11:Rat)/25)
    (low : ∀ e,mu≤q e) (high : ∀ e,mu≤1-q e)
    (fee : eta*(b:Rat)+(u:Rat)+(1:Rat)/2≤(b:Rat)*mu)
    {e : Edge l} (em : e∈H.edges) {i : Fin l} (ep : endpoint e i) :
    eta*(b:Rat)≤(K.shares e i:Rat) := by
  have a := invoice_lower H C b mu limit low high em ep
  have r := Rat.intCast_le_intCast.mpr (K.range e i).1
  push_cast at r
  grind

theorem available_invoice_margin (b u cap : Nat) {missing : Edge l→Nat}
    (mu : Rat) (limit : mu≤(11:Rat)/25)
    (low : ∀ e,mu≤q e) (high : ∀ e,mu≤1-q e)
    (fee : (cap:Rat)+(u:Rat)+(1:Rat)/2≤(b:Rat)*mu)
    (loss : ∀ e∈H.edges,missing e≤b*cap)
    {e : Edge l} (em : e∈H.edges) {i : Fin l} (ep : endpoint e i) :
    u≤invoice H C b e i ∧ debitInvoice H C missing e i≤b*(invoice H C b e i-u) := by
  have a := invoice_lower H C b mu limit low high em ep
  have r : cap+u≤invoice H C b e i := Rat.natCast_le_natCast.mp (by
    push_cast
    grind)
  have z := Nat.mul_le_mul_left b (show cap≤invoice H C b e i-u by omega)
  refine ⟨by omega,?_⟩
  unfold debitInvoice
  rw [dite_eq_left em]
  split <;> split <;> first | exact Nat.le_trans (loss e em) z | exact Nat.zero_le _

end BHPT.SmallCore.SafePairs.Native
