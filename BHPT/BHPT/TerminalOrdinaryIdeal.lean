module
public import BHPT.TerminalOrdinaryBudget

@[expose] public section

/-! Finite uncolored row calculation over the physical job roster.
Only secondary ports are omitted; their contribution is paid before
any host is selected. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)

noncomputable def uncoloredDegree (y : Fin v) :=
    ((List.finRange g).map fun i => B.ideal i y B.degreeField).sum

theorem uncolored_jobs (y : Fin v) :
    B.uncoloredDegree y =
      ((List.finRange D.jobs.length).map fun a =>
        ((List.finRange (B.job a).free).map fun i => (localDegree (B.job a) i:Rat)*
          (B.cell a).root.firstMass (B.cell a).trials y i).sum).sum := by
  unfold uncoloredDegree ideal total degreeField RootedBulk.firstMass
  rw [all_guests]

noncomputable def ordinaryEdges :=
    ((List.finRange D.jobs.length).map (fun a => ((B.job a).graph.edges.length:Rat))).sum

noncomputable def linkCharge (D : AtomDecomposition F K) :=
    2*(((List.finRange g).map fun i => (D i).linkCount).sum:Rat)

theorem uncolored_degree (cost : D.Costed w v limit) (valid : ∀ i,(D i).Sound)
    (y : Fin v) (q : Fin v→Rat) (q0 : 0≤anchorSum q)
    (sym : ∀ a z,(B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y)=2*q z) :
    (B.ordinaryEdges-linkCharge D)*(2*anchorSum q) ≤
      (v:Rat)*(B.uncoloredDegree y+B.sourcePlan (fun _ => 1) y) := by
  have h := rat_sum_map_le (List.finRange D.jobs.length) _ _ (fun a _ =>
    (B.cell a).root.degree_ideal (B.cell a).trials y (B.cell a).incident q (sym a))
  conv at h =>
    lhs
    arg 1
    arg 1
    ext a
    rw [Rat.mul_comm]
  rw [rat_sum_map_scale,rat_sum_map_scale,rat_sum_map_add] at h
  rw [B.uncolored_jobs]
  unfold sourcePlan
  simp only [Rat.mul_one]
  apply Rat.le_trans _ h
  rw [Rat.mul_comm (B.ordinaryEdges-linkCharge D)]
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  have b := B.secondary_total cost valid
  change B.ordinaryEdges ≤ _+linkCharge D at b
  grind

theorem linkCharge_uniform (cost : D.Costed w v limit)
    (L : Nat) (minLimit : ∀ i,L≤limit i) :
    (4*w*L:Nat)*linkCharge D ≤ (2*g*v:Nat) := by
  have h (i : Fin g) : (4*w*L)*(D i).linkCount≤v := by
    exact Nat.le_trans
      (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4*w) (Nat.mul_le_mul_right ((D i).linkCount) (minLimit i)))
      (cost.secondary i)
  unfold linkCharge
  have b := DegreeLedger.sum_map_le (List.finRange g) (fun i => (4*w*L)*(D i).linkCount) (fun _ => v)
    (fun i _ => h i)
  simp only [DegreeLedger.sum_map_const,List.length_finRange] at b
  have e := Rat.natCast_le_natCast.mpr b
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,Rat.natCast_mul,rat_sum_map_scale] at e ⊢
  have t := Rat.mul_nonneg (Rat.natCast_nonneg (a:=w)) (Rat.natCast_nonneg (a:=L))
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)

theorem secondary_degree_fee (cost : D.Costed w v limit)
    (w0 : 0<w) (L : Nat) (L0 : 0<L) (minLimit : ∀ i,L≤limit i)
    (hosts : g≤2*v) (y : Fin v) {m : Rat} (m0 : 0≤m) :
    (linkCharge D)*(2*((v:Rat)*m))/((v:Rat)*(v:Rat)) ≤ (2*m/(w:Rat)/(L:Rat))*(v:Rat) := by
  have h := linkCharge_uniform cost L minLimit
  have gv := Rat.natCast_le_natCast.mpr hosts
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have wp := Rat.natCast_pos.mpr w0
  have lp := Rat.natCast_pos.mpr L0
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h gv
  have b := Rat.le_trans h
    (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left gv (by decide : (0:Rat)≤2)) (Rat.le_of_lt vp))
  have pw := Rat.mul_pos wp lp
  have vw := Rat.mul_pos vp pw
  have c := Rat.mul_le_mul_of_nonneg_right b m0
  apply Rat.le_of_mul_le_mul_right _ vw
  have xi := Rat.mul_inv_cancel _ (Rat.ne_of_gt vp)
  have wi := Rat.mul_inv_cancel _ (Rat.ne_of_gt wp)
  have li := Rat.mul_inv_cancel _ (Rat.ne_of_gt lp)
  have half : (0:Rat)<2 := by decide
  have mlc (a b c : Rat) : a*(b*c)=b*(a*c) := by rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
  apply Rat.le_of_mul_le_mul_right _ half
  simp only [Rat.div_def,Rat.inv_mul_rev]
  have eq1 : (linkCharge D * (2 * ((v:Rat) * m)) * ((v:Rat)⁻¹*(v:Rat)⁻¹) *
    ((v:Rat)*((w:Rat)*(L:Rat))))*2 = (4*(w:Rat)*(L:Rat)*linkCharge D)*m := by
    calc
      _ = (2*2)*((w:Rat)*(L:Rat)*linkCharge D*m)*
          (((v:Rat)*(v:Rat)⁻¹)*((v:Rat)*(v:Rat)⁻¹)) := by simp only [Rat.mul_assoc,mlc,Rat.mul_comm]
      _ = _ := by rw [xi]; grind
  have eq2 : (2*m*(w:Rat)⁻¹*(L:Rat)⁻¹*(v:Rat)*
        ((v:Rat)*((w:Rat)*(L:Rat))))*2 = (2*(2*(v:Rat))*(v:Rat))*m := by
    calc
      _ = (2*2)*((v:Rat)*(v:Rat)*m)*
        (((w:Rat)*(w:Rat)⁻¹)*((L:Rat)*(L:Rat)⁻¹)) := by simp only [Rat.mul_assoc,mlc,Rat.mul_comm]
      _ = _ := by rw [wi,li]; grind
  rw [eq1,eq2]
  exact c
end BHPT.AtomPrep.PinMerge.BulkBoard
