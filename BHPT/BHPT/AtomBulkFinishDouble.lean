module
public import BHPT.AtomBulkFinishSingle
public import BHPT.AtomDecompJroot

@[expose] public section

/-! # Exact prices for adjacent ordinary positions

A two-coordinate prescription exposes two slots, the edge between
them, and all attachment edges incident at the two specified roles.
In particular no fixed primary edge can be charged twice. -/
namespace BHPT.AtomPrep
open Coins Binary Nibble BulkPattern
variable {v g c : Nat} {S : AtomTemplate v g}

namespace PinMerge.BulkMenu
variable {P : BulkPaint v g c} (st : BulkStatus v g) (σ : BulkTape v g c)
  (J : BulkMenu S P)

theorem double_slots (x t : Fin S.free) (i : x.val<t.val) (y z : Fin v)
    (k : Fin S.free) :
    J.slotVector st σ (double S.free x.val t.val y z) k =
      J.slotVector st σ (single S.free x.val y) k *
      J.slotVector st σ (single S.free t.val z) k := by
  rw [J.slot_at,J.slot_at,J.slot_at,fixed_double _ _ _ _ _ i t.isLt,
    fixed_single _ _ _ x.isLt,fixed_single _ _ _ t.isLt]
  by_cases a : k.val=x.val
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_right (show k.val≠t.val by omega)]
    exact (Rat.mul_one _).symm
  · rw [ite_eq_right a,ite_eq_right a]
    exact (Rat.one_mul _).symm

private theorem double_edge_inner (t e : LocalEdge S) (m : e∈S.graph.edges)
    (inside : t.high.val<S.free) (unfixed : e.high.val<S.free) (y z : Fin v) :
    J.edgeVector st σ (double S.free t.low.val t.high.val y z) e =
      if e=t then edgeFactor P st σ (J.edge t) y z else 1 := by
  have et : e.low.val<e.high.val := e.property
  have tt : t.low.val<t.high.val := t.property
  by_cases same : e=t
  · subst e
    rw [J.edge_at st σ _ t m,dite_eq_left inside,
      fixed_double _ _ _ _ _ tt inside,fixed_double _ _ _ _ _ tt inside,
      ite_eq_left (rfl : t=t),ite_eq_left (rfl : t.low.val=t.low.val),
      ite_eq_right (show t.high.val≠t.low.val by omega),
      ite_eq_left (rfl : t.high.val=t.high.val)]
    rfl
  rw [J.edge_at st σ _ e m,dite_eq_left unfixed,
    fixed_double _ _ _ _ _ tt inside,fixed_double _ _ _ _ _ tt inside,
    ite_eq_right same]
  by_cases a : e.low.val=t.low.val
  · have b : e.high.val≠t.high.val :=
      fun h => same (Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext h)))
    rw [ite_eq_left a,ite_eq_right (show e.high.val≠t.low.val by omega),ite_eq_right b]
    rfl
  rw [ite_eq_right a]
  by_cases b : e.low.val=t.high.val
  · rw [ite_eq_left b,ite_eq_right (show e.high.val≠t.low.val by omega),
      ite_eq_right (show e.high.val≠t.high.val by omega)]
    rfl
  · rw [ite_eq_right b];rfl

theorem double_edges (t e : LocalEdge S) (m : e∈S.graph.edges)
    (inside : t.high.val<S.free) (y z : Fin v) :
    J.edgeVector st σ (double S.free t.low.val t.high.val y z) e =
      (if e=t then edgeFactor P st σ (J.edge t) y z else 1) *
      (J.attachAt st σ t.low.val y e * J.attachAt st σ t.high.val z e) := by
  have tt : t.low.val<t.high.val := t.property
  unfold attachAt
  by_cases h : e.high.val<S.free
  · rw [J.double_edge_inner st σ _ _ m inside h,dite_eq_left h,dite_eq_left h,
      Rat.mul_one,Rat.mul_one]
  · have ne : e≠t := by rintro rfl;exact h inside
    rw [J.edge_at st σ _ _ m,ite_eq_right ne,dite_eq_right h,dite_eq_right h,
      dite_eq_right h,fixed_double _ _ _ _ _ tt inside,Rat.one_mul]
    by_cases a : e.low.val=t.low.val
    · rw [ite_eq_left a,ite_eq_left a,ite_eq_right (show e.low.val≠t.high.val by omega),Rat.mul_one]
      rfl
    rw [ite_eq_right a,ite_eq_right a,Rat.one_mul]
    by_cases b : e.low.val=t.high.val
    · rw [ite_eq_left b,ite_eq_left b];rfl
    · rw [ite_eq_right b,ite_eq_right b];rfl

theorem double_toll (t : LocalEdge S) (m : t∈S.graph.edges)
    (inside : t.high.val<S.free) (y z : Fin v) :
    J.toll st σ (double S.free t.low.val t.high.val y z) =
      edgeFactor P st σ (J.edge t) y z *
        (J.toll st σ (single S.free t.low.val y) *
         J.toll st σ (single S.free t.high.val z)) := by
  let x : Fin S.free := ⟨t.low.val,edge_free J.incident t m⟩
  let a : Fin S.free := ⟨t.high.val,inside⟩
  have order : x.val<a.val := t.property
  have slots := List.map_congr_left (l := List.finRange S.free)
    (fun k _ => J.double_slots st σ x a order y z k)
  have edges := List.map_congr_left (l := S.graph.edges)
    (fun e l => J.double_edges st σ t e l inside y z)
  have insideProduct := bulk_product_at S.graph.nodup m
    (fun e => if e=t then edgeFactor P st σ (J.edge t) y z else 1)
    (fun _ _ n => ite_eq_right n)
  rw [ite_eq_left rfl] at insideProduct
  unfold toll
  rw [slots,edges,prod_map_mul,prod_map_mul,prod_map_mul,insideProduct,
    List.map_congr_left (J.single_edges st σ x y),
    List.map_congr_left (J.single_edges st σ a z)]
  dsimp only [x,a]
  grind

end PinMerge.BulkMenu
end BHPT.AtomPrep
