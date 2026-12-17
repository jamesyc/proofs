module
public import BHPT.AtomBulkFinishDoorPrice

@[expose] public section

/-! # Charge only realized contacts at a specified host
The smaller jobwise error applies once per attached contact.  The
larger absolute ceiling is paid solely on two-ended jobs. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α δ e ε μ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {H : List (HubPlacement v g)}
    {A : PublicBulk P K D b r α ρ}
    {L : BulkLocal S P I (rosterHome H) r p ρ} {F : SparsePalette v g}




def contact (S : AtomTemplate v g) (i : Fin S.fixed) (z : Fin v) : Nat :=
  if S.anchor i=z then 1 else 0

def dualContact (S : AtomTemplate v g) (i : Fin S.fixed) (z : Fin v) : Nat :=
  if 2≤S.fixed ∧ S.anchor i=z then 1 else 0

namespace BulkLocal
variable (L) (U : SpurChain L.root)
    (W : BulkWindow A st σ δ e ε μ) (live : A.Active st σ (L.menu U false))
    (cap : (v:Rat)*p≤α)
    (stock : InkSupply P I (F.ground H r) ρ)
    (prior : Trace v) (space : L.ground=(F.withEarlier H r prior).ground H r)


noncomputable def arm (st : BulkStatus v g) (σ : BulkTape v g c)
    (Q : BulkGround (rosterHome H) r) (i : Fin S.fixed) (y z : Fin v) : Rat :=
  if S.anchor i=z ∧ i.val=L.root.primary then
    postedSlot P I.ordinarySlot Q st σ S.guest y*((v:Rat)*L.source.forward z y)
  else 0

include W live cap stock space in
theorem exterior_paid (i : Fin S.fixed) (y z : Fin v) :
    (v:Rat)*(L.menu U false).arc st σ (L.root.exterior i) y z ≤
      postedEdge P I.ordinaryEdge (F.ground H r) st σ y z*
        L.arm st σ (F.ground H r) i y z +
      roleError K α ρ δ e ε μ*(contact S i z:Rat) +
      BulkDemand.publicCap K α ρ δ e μ*(dualContact S i z:Rat) := by
  rw [arm,contact,dualContact]
  by_cases hit : S.anchor i=z
  case neg =>
    rw [BulkMenu.external_arc,ite_eq_right hit,ite_eq_right (fun h => hit h.1),
      ite_eq_right hit,ite_eq_right (fun h => hit h.2)]
    simp only [Rat.natCast_ofNat,Rat.mul_zero,Rat.add_zero]
    exact Rat.le_refl
  subst z
  rw [ite_eq_left rfl,Rat.natCast_ofNat,Rat.mul_one]
  by_cases sole : S.fixed=1
  · have eq : i.val=L.root.primary := by have := L.root.index (by omega);omega
    have notTwo : ¬(2≤S.fixed ∧ S.anchor i=S.anchor i) := by omega
    rw [ite_eq_right notTwo,ite_eq_left (And.intro rfl eq),Rat.natCast_ofNat,
      Rat.mul_zero,Rat.add_zero]
    exact L.unique_first U W live cap stock prior space i sole y
  have many : 2≤S.fixed := by have := i.isLt;omega
  rw [ite_eq_left (And.intro many rfl),Rat.natCast_ofNat,Rat.mul_one,
    BulkMenu.external_arc,ite_eq_left rfl]
  let x : Fin S.free := ⟨(L.root.exterior i).low.val,
    edge_free L.incident _ (L.root.exterior_spec i).1⟩
  obtain ⟨l,q⟩ := single_size S.free _ y x.isLt
  have hi := W.absolute live (L.marked_rule U false cap) _ l (by rw [q]; simp)
  rw [q,List.length_singleton,Rat.pow_one] at hi
  apply Rat.le_trans hi.2
  have a := W.err0
  split
  · have lo := L.ordinary_nonneg (st:=st) (σ:=σ) stock y (S.anchor i)
    unfold ordinary at lo
    exact (show ∀ a b c : Rat,0≤a→0≤b→c≤a+b+c by intros;grind) _ _ _ lo a
  rw [Rat.mul_zero,Rat.zero_add]
  exact (show ∀ a b : Rat,0≤a→b≤a+b by intros;grind) _ _ a

end BulkLocal
end BHPT.AtomPrep.PinMerge
