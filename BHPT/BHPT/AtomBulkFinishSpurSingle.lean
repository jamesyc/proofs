module
public import BHPT.AtomBulkFinishSpurPeak

@[expose] public section

/-! # The true marked-slot toll and the mixed parent kernel
The parent may be incident to the second boundary edge. No charge for
that role is thrown away in the factorization: it occurs on both sides.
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
variable (L) (U : SpurChain L.root)
    (loose : L.Loose U)
    (W : BulkWindow A st σ δ e ε μ) (live : A.Active st σ (L.menu U false))
    (cap : (v:Rat)*p≤α)


include loose in
theorem marked_toll (x : Fin S.free) (y : Fin v) (tip : U.marked x.val=true)
    (st : BulkStatus v g) (σ : BulkTape v g c) :
    (L.book false).toll st σ (single S.free x.val y)=
      slotFactor P st σ I.ordinarySlot S.guest y := by
  rw [(L.book false).ordinary_toll st σ L.root x y (loose _ tip),
    L.first_charge]
  by_cases a : 0<S.fixed
  · have cut : x.val+1≠S.free := fun eq => Bool.false_ne_true ((U.primary a x.val eq).symm.trans tip)
    rw [dite_eq_left a,ite_eq_right cut,Rat.mul_one]
    rfl
  rw [dite_eq_right a,Rat.mul_one]
  rfl

include loose W live cap in
theorem marked_one (x : Fin S.free) (y : Fin v) (tip : U.marked x.val=true) :
    Box ((v:Rat)*(L.menu U false).role st σ x y-
      (if (L.ground.exclusions S).pass [y] then slotFactor P st σ I.ordinarySlot S.guest y else 0))
      (roleError K α ρ δ e ε μ) := by
  obtain ⟨l,q⟩ := single_size S.free _ y x.isLt
  have h := L.price_new U W live cap _ l (by rw [q];simp)
  rw [ask,U.unit_single L.trials x y,ite_eq_left tip,L.marked_toll U loose x y tip,
    Rat.mul_one,q,List.length_singleton,Rat.pow_one] at h
  exact h

noncomputable def prependPrice (_L : BulkLocal S P I (rosterHome H) r p ρ)
    (st : BulkStatus v g) (σ : BulkTape v g c) (y z : Fin v) : Rat :=
  edgeFactor P st σ I.ordinaryEdge y z*slotFactor P st σ I.ordinarySlot S.guest y

include loose W live cap in
theorem marked_two (t : LocalEdge S) (m : t∈S.graph.edges)
    (inside : t.high.val<S.free) (y z : Fin v) (tip : U.marked t.low.val=true) :
    let X := single S.free t.high.val z
    Box ((v:Rat)^2*(L.menu U false).arc st σ t y z-
      (if (L.ground.exclusions S).pass [y,z] then
        L.prependPrice st σ y z*((L.book false).toll st σ X*
          unitPrice L.root L.trials X (L.root.start L.trials.order_pos)) else 0))
      (roleError K α ρ δ e ε μ) := by
  obtain ⟨l,q⟩ := double_size S.free t.low.val t.high.val y z t.property inside
  have h := L.price_new U W live cap _ l (by rw [q];simp)
  have edge : (L.book false).edge t=I.ordinaryEdge := ite_eq_left (Or.inl inside)
  have small : t.low.val<S.free := Nat.lt_trans t.property inside
  rw [ask,U.unit_double L.trials t m inside y z,ite_eq_left tip,
    (L.book false).double_toll st σ t m inside y z,edge,
    L.marked_toll U loose ⟨_,small⟩ y tip,q] at h
  dsimp only
  rw [BulkMenu.arc,edgeWord,dite_eq_left inside,prependPrice,
    show ∀ a b c d : Rat,(a*b)*(c*d)=a*(b*c)*d by intros;grind]
  exact h

include W cap in
theorem slot_nonnegative (source : A.Active st σ (L.book false))
    (x : Fin S.free) (z : Fin v) :
    0≤(v:Rat)*(L.book false).role st σ x z ∧
    (v:Rat)*(L.book false).role st σ x z≤BulkDemand.publicCap K α ρ δ e μ := by
  obtain ⟨_,_,_,_,N,s⟩ := W.sizes
  have low := PublicBulk.stock_floor W.sample W.loss source W.static (bulk_test_size N s).2.2 W.slack
  have stock : 0<(L.book false).stock st σ := by have u := W.min;grind
  obtain ⟨l,q⟩ := single_size S.free _ z x.isLt
  have high := W.absolute source (L.rule false cap) _ l (by rw [q];simp)
  rw [q,List.length_singleton,Rat.pow_one] at high
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg ((L.book false).probability_nonneg st σ _ stock),high.2⟩

end BulkLocal
end BHPT.AtomPrep.PinMerge
