module
public import BHPT.AtomBulkFinishBoard

@[expose] public section

/-! # Regroup the actual observations at their original primary ports

A site can be switched off by giving it width zero (for example the
root itself in a child-to-parent edge test). Every remaining site has
the same outside multiplier. The primary observable in this formula
is centered before any secondary name has been exposed. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

variable {B : BulkBoard R v c}

structure BulkReport (B : BulkBoard R v c) (i : Fin g) where
  targets : Trace v
  item : ∀ a,B.Idx a→B.Entry a
  weight : B.Field Rat
  width : B.Field Nat
  small : ∀ a x,width a x≤(B.job a).siteWeight x
  bounded : ∀ a x,Box (weight a x) (width a x:Rat)
  factor : Rat
  height : Rat
  pos : 0≤height
  caps : ∀ a x,width a x≠0→pins (item a x).shape=targets ∧ (item a x).norm=height
  equal : ∀ a∈D.atGuest i,∀ x,width a x≠0→(item a x).multiplier=factor

namespace BulkReport
variable (T : BulkReport B i)

def peak := B.floor⁻¹ * B.amp^T.targets.length
def ticket := T.height*T.peak

noncomputable def correction (a) (x : B.Idx a) (u : Fin v) : Rat :=
  T.weight a x*(T.item a x).increment (B.prior a) (R.ExceptionalPrimary a) u

noncomputable def payload : R.SiteArray B.label B.slots B.edges i :=
  fun a x _ u => T.correction a x u

noncomputable def post (z : Fin (F i).order) (u : Fin v) :=
  R.sitePost B.label B.slots B.edges i .primary [] T.payload z u

noncomputable def delivered :=
  ((D i).anchors.map fun z => T.post z (B.label i z)).sum

noncomputable def goal : Rat :=
  B.total i fun a x => T.weight a x*(T.item a x).target

noncomputable def observed : Rat :=
  B.total i fun a x => T.weight a x*(T.item a x).actual

theorem peak0 : 0≤T.peak :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive))
    (Rat.pow_nonneg (Rat.le_trans (by decide) B.window.constant))

theorem ticket0 : 0≤T.ticket := Rat.mul_nonneg T.pos T.peak0

theorem zero {a} {x : B.Idx a} (w : T.width a x=0) : T.weight a x=0 := by
  have u := T.bounded a x
  rw [w,Rat.natCast_ofNat] at u
  exact Rat.le_antisymm u.2 (by simpa only [Rat.neg_zero] using u.1)

theorem bare (a) (h : ¬0<(B.job a).fixed) (x u) : T.correction a x u=0 := by
  rw [correction,BulkDemand.increment,ite_eq_right (fun h' => h h'.2.1),Rat.mul_zero]

theorem priced : R.Priced B.label B.slots B.edges i .primary [] T.payload T.peak := by
  intro a _ z _ x u
  change Box (T.correction a x u) _
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(B.job a).siteWeight x)) T.peak0
  have nil : Box 0 (((B.job a).siteWeight x:Rat)*T.peak) := ⟨by grind,q⟩
  by_cases hz : T.width a x=0
  · rw [correction,T.zero hz,Rat.zero_mul]; exact nil
  have b := (T.item a x).centered B.supply B.rate B.bank.probability u
  rw [BulkDemand.bound,(T.caps a x hz).1] at b
  unfold correction BulkDemand.increment
  split
  · exact ((T.bounded a x).mul b).weaken
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (T.small a x)) T.peak0)
  rw [Rat.mul_zero]
  exact nil

theorem original_cap (cost : D.Costed w N limit) (dom : D.Recrop U) (z u) :
    Box (T.post z u) ((U.fixedTest i [] z:Rat)*T.peak) :=
  dom.sitePost_box cost R B.label B.slots B.edges i .primary [] T.payload T.peak T.peak0 T.priced z u

theorem receipt (cost : D.Costed w N limit) :
    T.delivered=B.total i (fun a x => T.correction a x
      ((B.cell a).root.start (B.cell a).trials.order_pos)) :=
  B.primary_total cost i T.correction T.bare

theorem residual (cost : D.Costed w N limit) :
    B.total i (fun a x => T.weight a x *
      ((T.item a x).actual - T.factor*(T.item a x).offered (B.prior a) (R.ExceptionalPrimary a))) =
      T.observed-T.factor*(T.goal+T.delivered) := by
  rw [T.receipt cost,observed,goal,←B.add,←B.scalar,←B.sub]
  apply congrArg (B.total i)
  funext a x
  unfold BulkDemand.offered correction
  grind

end BulkReport
end BHPT.AtomPrep.PinMerge
