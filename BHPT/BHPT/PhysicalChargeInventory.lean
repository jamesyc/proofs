module
public import BHPT.PhysicalChargePrice

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState
open PinMerge FamilyAnchorState.NativeAnchorRun Binary AtomDecomposition
variable {v g K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}

def taxWeight (D : AtomDecomposition F K) (w : Nat) : SourceWeight F :=
  fun i x=>w*anchorCharge D i x

theorem tax_measured (A : FamilyAnchorState D v O E) (priced : A.exactCharges)
    (y : Fin v) (w : Nat) :
    A.measuredWeight (taxWeight D w) [y]=w*labelMultiplicity A.S.charges y := by
  rw [priced,sourceColumn,←series_mul,measuredWeight]
  apply congrArg Series
  funext i
  unfold measuredRow sourceRow
  have h := SmallCore.mass_scale ((D i).placedIDs (A.A i).1) w (fun a=>
    if y=A.label i a then anchorCharge D i a else 0)
  unfold SmallCore.mass at h
  rw [←h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases e : y=A.label i a <;> simp [taxWeight,e,eq_comm]

theorem tax_amount (good : D.Sound) (i : Fin g) :
    ((D i).anchors.map (taxWeight D w i)).sum≤w*(5*(D i).newOrder.length) := by
  rw [show ((D i).anchors.map (taxWeight D w i)).sum=
        w*((D i).anchors.map (anchorCharge D i)).sum from
          SmallCore.mass_scale _ _ (anchorCharge D i)]
  apply Nat.mul_le_mul_left
  unfold anchorCharge
  rw [Graph.sum_map_add,(good i).link_sum,AnchorTopology.anchors,List.map_append,List.sum_append]
  have old (x) (h : x∈(D i).old) :
      (if x∈(D i).newOrder then 1 else 0:Nat)=0 :=
    ite_eq_right (fun t=>(good i).new_not_old t h)
  have fresh (x) (h : x∈(D i).newOrder) :
      (if x∈(D i).newOrder then 1 else 0:Nat)=1 := ite_eq_left h
  rw [List.map_congr_left old,List.map_congr_left fresh,
    DegreeLedger.sum_map_const,DegreeLedger.sum_map_const]
  have h := (good i).link_bound
  omega

end BHPT.AtomPrep.FamilyAnchorState

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Binary
variable {g v w l K : Nat} {F : Family g} (S : Stage F K w l v) (C : S.Crops)
    (few : g≤2*v) (w0 : 0<w) (l0 : 0<l)

include few w0 l0 in
theorem tax_inventory : (S.result C).mass (taxWeight (S.result C) w)≤2*v*v := by
  have row (i) : ((S.result C i).anchors.map (taxWeight (S.result C) w i)).sum≤v := by
    apply Nat.le_trans (tax_amount (S.sound C) i)
    have x := (Nat.le_div_iff_mul_le
      (Nat.mul_pos (Nat.mul_pos (by decide : 0<8) w0) l0)).mp (S.fresh_width C w0 l0 i)
    rw [Nat.mul_comm] at x
    rw [←Nat.mul_assoc]
    apply Nat.le_trans _ x
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega : w*5≤8*w)
      (Nat.le_mul_of_pos_right _ l0))
  unfold mass
  apply Nat.le_trans (series_le _ (fun _=>v) row)
  rw [series_flat]
  exact Nat.mul_le_mul_right _ few

theorem tax_width (big : 16≤v.log2) (sc : AnchorScale w K v)
    (cheap : w≤(max 2 v.log2)^2) (i) (x) (m : x∈(S.result C i).newOrder) :
    taxWeight (S.result C) w i x≤taxWidth v := by
  have d0 := (degree_load_bits big).1
  have h : loadBits v≤(max 2 v.log2)^2 := by
    unfold loadBits
    rw [Nat.max_eq_right (by omega : 2≤v.log2),Nat.pow_two]
    have z := Nat.mul_le_mul_right v.log2 (by omega : 2≤v.log2)
    omega
  have a : w*loadBits v≤(max 2 v.log2)^4 :=
    (show (max 2 v.log2)^2*(max 2 v.log2)^2=(max 2 v.log2)^4 by
      rw [←Nat.pow_add]) ▸ Nat.mul_le_mul cheap h
  have apply' := Nat.mul_le_mul_left w (S.rail_charge C i x m)
  have cap : topCut w K v+1≤2*topCut w K v := by
    have g := sc.room
    have t : 0<topCut w K v := Nat.mul_pos (by omega : 0<baseCut w K v) (Nat.pow_pos (by decide))
    omega
  apply Nat.le_trans apply' (Nat.le_trans _ (Nat.le_succ _))
  apply (Nat.le_div_iff_mul_le d0).mpr
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap))
  rw [show w*(2*topCut w K v)*loadBits v=topCut w K v*(2*(w*loadBits v)) by ac_rfl]
  apply Nat.le_trans _ sc.sparse
  apply Nat.mul_le_mul_left
  rw [logPower,show 10=6+4 from rfl,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_self_pow (by decide) _)) a

end BHPT.AtomPrep.Decomp.Stage
