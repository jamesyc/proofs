module
public import BHPT.AtomBulkFinishPrior

@[expose] public section

/-! # The concrete single and adjacent role tests in (C) and (G)

Only the last free endpoint of a prescribed pattern can see the
primary. All remaining fixed factors are kept *outside* the average.
The clipped score is well-defined even when a forbidden tag has rate
zero; no lower rate bound is requested for a forbidden tag.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern
variable {v g c r : Nat} {home : Fin g→Fin v→Prop} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {L : BulkLocal S P I home r p ρ} {Q : BulkGround home r}

structure BulkDemand (L : BulkLocal S P I home r p ρ) (Q : BulkGround home r)
    (st : BulkStatus v g) (σ : BulkTape v g c) where
  shape : BulkPattern v
  size : shape.length=S.free
  few : (pins shape).length≤3
  pivot : Fin v
  hit : pivot∈pins shape
  position : Nat
  regular : Prop
  base : Rat
  norm : Rat
  norm0 : 0≤norm
  limit : Q.common S.guest (pins shape) → 0≤base ∧ base≤norm
  factors : regular → (L.book false).toll st σ shape =
    base * (L.book false).primaryFactor st σ L.root position pivot

namespace BulkDemand
variable (L : BulkLocal S P I home r p ρ) (Q : BulkGround home r)
    (U : InkSupply P I Q ρ) (st : BulkStatus v g) (σ : BulkTape v g c)

include L U in
theorem slot_bound (y : Fin v) (m : y∉Q.banned (.inr S.guest)) :
    0≤slotFactor P st σ I.ordinarySlot S.guest y ∧
    slotFactor P st σ I.ordinarySlot S.guest y≤ρ⁻¹ :=
  rawFactor_price _ _ L.rate (U.fresh _ _ m _ (.inl rfl))

include L U in
theorem edge_bound (y z : Fin v) (m : y∉Q.banned (.inl z)) :
    0≤edgeFactor P st σ I.ordinaryEdge y z ∧ edgeFactor P st σ I.ordinaryEdge y z≤ρ⁻¹ := by
  have d : y≠z := fun e => m (e.symm ▸ Q.inside _ _ (radius_self _ _ _))
  rw [edgeFactor_of_ne P st σ I.ordinaryEdge y z d]
  exact rawFactor_price _ _ L.rate (U.edge _ _ m d _ (.inl rfl))

noncomputable def one (U : InkSupply P I Q ρ) (x : Fin S.free) (y : Fin v) :
    BulkDemand L Q st σ where
  shape := single S.free x.val y
  size := (single_size _ _ y x.isLt).1
  few := by rw [(single_size _ _ y x.isLt).2];simp
  pivot := y
  hit := by rw [(single_size _ _ y x.isLt).2];simp
  position := x.val
  regular := ¬L.root.Special x.val
  base := slotFactor P st σ I.ordinarySlot S.guest y
  norm := ρ⁻¹
  norm0 := Rat.le_of_lt (Rat.inv_pos.mpr L.rate)
  limit h := slot_bound (Q:=Q) (L:=L) (U:=U) (st:=st) (σ:=σ) y (h.1 _ (by rw [(single_size _ _ y x.isLt).2];simp))
  factors := (L.book false).ordinary_toll st σ L.root x y

noncomputable def two (U : InkSupply P I Q ρ) (t : LocalEdge S)
    (m : t∈S.graph.edges) (inside : t.high.val<S.free) (y z : Fin v) :
    BulkDemand L Q st σ where
  shape := double S.free t.low.val t.high.val y z
  size := (double_size S.free t.low.val t.high.val y z t.property inside).1
  few := by rw [(double_size S.free t.low.val t.high.val y z t.property inside).2];simp
  pivot := z
  hit := by rw [(double_size S.free t.low.val t.high.val y z t.property inside).2];simp
  position := t.high.val
  regular := ¬L.root.Special t.low.val ∧ ¬L.root.Special t.high.val
  base := edgeFactor P st σ I.ordinaryEdge y z *
    (slotFactor P st σ I.ordinarySlot S.guest y*slotFactor P st σ I.ordinarySlot S.guest z)
  norm := ρ⁻¹*(ρ⁻¹*ρ⁻¹)
  norm0 := by
    have u := Rat.le_of_lt (Rat.inv_pos.mpr L.rate)
    exact Rat.mul_nonneg u (Rat.mul_nonneg u u)
  limit := by
    intro h
    rw [(double_size S.free t.low.val t.high.val y z t.property inside).2] at h
    have a := slot_bound (Q:=Q) (L:=L) (U:=U) (st:=st) (σ:=σ) y (h.1 y (by simp))
    have b := slot_bound (Q:=Q) (L:=L) (U:=U) (st:=st) (σ:=σ) z (h.1 z (by simp))
    have m := edge_bound (Q:=Q) (L:=L) (U:=U) (st:=st) (σ:=σ) y z ((List.pairwise_cons.mp h.2).1 z (by simp))
    have pos := Rat.le_of_lt (Rat.inv_pos.mpr L.rate)
    have u := Rat.mul_nonneg a.1 b.1
    have l := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.2 b.1)
      (Rat.mul_le_mul_of_nonneg_left b.2 pos)
    exact ⟨Rat.mul_nonneg m.1 u, Rat.le_trans (Rat.mul_le_mul_of_nonneg_right m.2 u)
      (Rat.mul_le_mul_of_nonneg_left l pos)⟩
  factors := by
    intro h
    rw [(L.book false).internal_toll st σ L.root t m inside y z h.1 h.2]
    have e : (L.book false).edge t=I.ordinaryEdge :=
      ite_eq_left (Or.inl inside)
    rw [e]
    change _ * (slotFactor P st σ I.ordinarySlot S.guest y *
      (slotFactor P st σ I.ordinarySlot S.guest z * _))=_
    grind

end BulkDemand

namespace BulkDemand
variable (T : BulkDemand L Q st σ)

open scoped Classical in
noncomputable def multiplier : Rat :=
  if Q.common S.guest (pins T.shape) then T.base else 0

noncomputable def actual : Rat :=
  (v:Rat)^(pins T.shape).length * (L.book false).probability st σ T.shape

def target : Rat := unitAverage L.root L.trials T.shape

noncomputable def fuel (u : Fin v) : Rat :=
  if T.position+1=S.free then edgeFactor P st σ I.ordinaryEdge T.pivot u else 1

open scoped Classical in
noncomputable def source (u : Fin v) : Rat :=
  if Q.clear (pins T.shape) u then T.fuel u * unitPrice L.root L.trials T.shape u else 0

theorem multiplier_price : 0≤T.multiplier ∧ T.multiplier≤T.norm := by
  classical
  by_cases h : Q.common S.guest (pins T.shape)
  · rw [multiplier,ite_eq_left h]
    exact T.limit h
  · rw [multiplier,ite_eq_right h]
    exact ⟨Rat.le_refl,T.norm0⟩

def bound (α : Rat) : Rat := ρ⁻¹*(α^(pins T.shape).length)

theorem source_bound (U : InkSupply P I Q ρ) (rate : (v:Rat)*p≤α)
    (small : ρ≤1) (u : Fin v) : 0≤T.source u ∧ T.source u≤T.bound α := by
  have a := price_positive L.root L.trials T.shape L.positive T.size u
  have b := (unit_price_bound L.root L.trials L.positive T.shape T.size α rate u).2
  have c := Rat.le_of_lt (Rat.inv_pos.mpr L.rate)
  unfold source bound
  split
  next far =>
    have k : 0≤T.fuel u ∧ T.fuel u≤ρ⁻¹ := by
      unfold fuel
      split
      · exact edge_bound (Q:=Q) (L:=L) (U:=U) (st:=st) (σ:=σ) T.pivot u (far _ T.hit)
      · have f := Rat.mul_le_mul_of_nonneg_right small c
        rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt L.rate),Rat.one_mul] at f
        exact ⟨by decide,f⟩
    exact ⟨Rat.mul_nonneg k.1 a,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right k.2 a)
      (Rat.mul_le_mul_of_nonneg_left b c)⟩
  next => exact ⟨Rat.le_refl,Rat.mul_nonneg c (Rat.le_trans a b)⟩

theorem target_bound (rate : (v:Rat)*p≤α) (small : ρ≤1) :
    0≤T.target ∧ T.target≤T.bound α := by
  have a := unitAverage_bound L.root L.trials T.shape L.positive T.size rate
  have f := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt (Rat.inv_pos.mpr L.rate))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt L.rate),Rat.one_mul] at f
  have b := Rat.mul_le_mul_of_nonneg_right f (Rat.le_trans a.1 a.2)
  rw [Rat.one_mul] at b
  exact ⟨a.1,Rat.le_trans a.2 b⟩

theorem centered (U : InkSupply P I Q ρ) (rate : (v:Rat)*p≤α)
    (small : ρ≤1) (u : Fin v) : Box (T.source u-T.target) (T.bound α) := by
  obtain ⟨a,b⟩ := T.source_bound U rate small u
  obtain ⟨c,d⟩ := T.target_bound rate small
  constructor <;> grind

end BulkDemand
end BHPT.AtomPrep.PinMerge
