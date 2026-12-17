module
public import BHPT.AtomBulkFinishSpurSingle

@[expose] public section

/-! # An exact deletion account for a fresh child

On a compatible pair, the marked two-coordinate gate decomposes as
the two singleton gates. Thus the only lost-parent cost comes from
a fixed address ruled out for the *child*. On the positive upper side
even this cost vanishes. No independence of admitted events is used.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α δ e ε μ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {H : List (HubPlacement v g)}
    {A : PublicBulk P K D b r α ρ}
    {L : BulkLocal S P I (rosterHome H) r p ρ} {F : SparsePalette v g}


namespace BulkDeviation

/-- Exact omission on a gated product, without a lower estimate on
the nominal weighted price of the parent. -/
theorem gated_product {x y u h k p t : Rat} (gate left right : Bool)
    {common : Prop} [Decidable common]
    (join : common→(gate=true↔left=true∧right=true))
    (sub : gate=true→common)
    (gain : common→0≤h ∧ h≤k)
    (edge : Box (x - if gate then h*u else 0) p)
    (site : Box (y - if right then u else 0) p)
    (nn : 0≤y) (high : y≤t)
    (k0 : 0≤k) :
    BulkDeviation (x-(if common then h else 0)*y)
      (p+k*p) (if left then 0 else k*t) True := by
  have p0 : 0≤p := by obtain ⟨a,b⟩ := site;grind
  have kp := Rat.mul_nonneg k0 p0
  have kt := Rat.mul_nonneg k0 (Rat.le_trans nn high)
  have toll : 0≤(if left then 0 else k*t) := by split;exact Rat.le_refl;exact kt
  by_cases e : common
  · rw [ite_eq_left e]
    have price := gain e
    cases l : left with
    | true =>
      have h1 : gate=right := Bool.eq_iff_iff.mpr (by simp only [join e,l,eq_self,true_and])
      rw [h1,show (if right then h*u else 0)=h*(if right then u else 0) by
        split; rfl; exact (Rat.mul_zero _).symm] at edge
      have amount : Box h k := ⟨by grind,price.2⟩
      have r := edge.add (amount.mul site).neg
      rw [show ∀ a b c d : Rat,a-b*c + -(b*(d-c))=a-b*d by intros;grind] at r
      exact BulkDeviation.within (by simp) r
    | false =>
      rw [ite_eq_right (fun t => Bool.false_ne_true (l.symm.trans (((join e).mp t).1)))] at edge
      have lo := Rat.mul_nonneg price.1 nn
      have hi := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right price.2 nn)
        (Rat.mul_le_mul_of_nonneg_left high k0)
      simp only [Bool.false_eq_true,ite_false]
      obtain ⟨a,b⟩ := edge
      constructor
      · constructor <;> grind
      intro _
      grind
  rw [ite_eq_right (fun t => e (sub t))] at edge
  rw [ite_eq_right e,Rat.zero_mul]
  exact within toll (edge.weaken (by grind))

end BulkDeviation
end BHPT.AtomPrep.PinMerge
