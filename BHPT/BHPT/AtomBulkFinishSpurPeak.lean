module
public import BHPT.AtomBulkFinishBothPay
public import BHPT.AtomBulkFinishProtected
public import BHPT.AtomDecompANmenu

@[expose] public section

/-! # Measured prescribed roles under uniform last-edge transitions

Both weights are evaluated at the same public colors. Gate equality is
literal: changing the prior does not change the filter. In particular
we can compare the two laws on any unchanged one- or two-site test
without redrawing a label or assuming the missing templates survived.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α δ e ε μ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {H : List (HubPlacement v g)}
    {A : PublicBulk P K D b r α ρ}
    {L : BulkLocal S P I (rosterHome H) r p ρ} {F : SparsePalette v g}

namespace BulkLocal
variable (L) (U : SpurChain L.root) (st : BulkStatus v g) (σ : BulkTape v g c)


/-- Every selected endpoint is clear of *secondary* boundary edges.
The first boundary and the internal parents are covered by SpurChain. -/
def Loose : Prop := ∀ i,U.marked i=true→¬L.root.Special i

noncomputable def ask (X : BulkPattern v) (m : Rat) : Rat :=
  if (L.ground.exclusions S).pass (pins X) then (L.book false).toll st σ X * m else 0

noncomputable def tollFree (x : Fin S.free) (y : Fin v) :=
  (L.book false).toll st σ (single S.free x.val y)

variable {st σ}
variable (W : BulkWindow A st σ δ e ε μ)
    (source : A.Active st σ (L.book false)) (live : A.Active st σ (L.menu U false))
    (cap : (v:Rat)*p≤α)

include W source cap in
theorem price_old (X : BulkPattern v) (size : X.length=S.free) (few : (pins X).length≤3) :
    Box ((v:Rat)^(pins X).length*(L.book false).probability st σ X-
      L.ask st σ X (unitPrice L.root L.trials X (L.root.start L.trials.order_pos)))
      (roleError K α ρ δ e ε μ) := by
  have h := W.gate source (L.rule false cap) X size few
  dsimp only at h
  rw [PublicBulk.active_mask source] at h
  rw [ask,unitPrice,show ∀ a b c : Rat,a*(b*c)=b*(a*c) from fun _ _ _ => by grind]
  exact h

include W live cap in
theorem price_new (X : BulkPattern v) (size : X.length=S.free) (few : (pins X).length≤3) :
    Box ((v:Rat)^(pins X).length*(L.menu U false).probability st σ X-
      L.ask st σ X (U.unitPrice L.trials X (L.root.start L.trials.order_pos)))
      (roleError K α ρ δ e ε μ) := by
  have h := W.gate live (L.marked_rule U false cap) X size few
  dsimp only at h
  rw [PublicBulk.active_mask live] at h
  rw [ask,SpurChain.unitPrice,show ∀ a b c : Rat,a*(b*c)=b*(a*c) from fun _ _ _ => by grind]
  exact h

include W source live cap in
theorem unaffected (X : BulkPattern v) (size : X.length=S.free) (few : (pins X).length≤3)
    (unchanged : ∀ u,U.unitPrice L.trials X u=unitPrice L.root L.trials X u) :
    Box ((v:Rat)^(pins X).length*
      ((L.menu U false).probability st σ X-(L.book false).probability st σ X))
      (roleError K α ρ δ e ε μ+roleError K α ρ δ e ε μ) := by
  have h := L.price_new U W live cap X size few
  rw [unchanged] at h
  have t := h.add (L.price_old W source cap X size few).neg
  rw [show ∀ a b c d : Rat,a*b-d + -(a*c-d)=a*(b-c) by intros;grind] at t
  exact t

include W source live cap in
theorem unaffected_site (x : Fin S.free) (y : Fin v) (plain : U.marked x.val=false) :
    Box ((v:Rat)*((L.menu U false).role st σ x y-(L.book false).role st σ x y))
      (roleError K α ρ δ e ε μ+roleError K α ρ δ e ε μ) := by
  obtain ⟨l,q⟩ := single_size S.free _ y x.isLt
  have h := L.unaffected U W source live cap _ l (by rw [q];simp)
    (fun u => by rw [U.unit_single L.trials x y u,plain,ite_eq_right (by decide)])
  rw [q,List.length_singleton,Rat.pow_one] at h
  exact h

include W source live cap in
theorem unaffected_pair (t : LocalEdge S) (m : t∈S.graph.edges) (inside : t.high.val<S.free)
    (y z : Fin v) (plain : U.marked t.low.val=false) :
    Box ((v:Rat)^2*((L.menu U false).arc st σ t y z-(L.book false).arc st σ t y z))
      (roleError K α ρ δ e ε μ+roleError K α ρ δ e ε μ) := by
  obtain ⟨l,q⟩ := double_size S.free t.low.val t.high.val y z t.property inside
  have h := L.unaffected U W source live cap _ l (by rw [q];simp)
    (fun u => by rw [U.unit_double L.trials t m inside y z u,plain,ite_eq_right (by decide)])
  rw [q] at h
  rw [BulkMenu.arc,BulkMenu.arc,edgeWord,dite_eq_left inside]
  exact h

end BulkLocal
end BHPT.AtomPrep.PinMerge
