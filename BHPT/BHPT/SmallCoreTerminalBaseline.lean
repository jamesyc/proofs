module
public import BHPT.SmallCoreTerminalFlowRate

@[expose] public section

/-! The unrounded baseline is exactly the affine load-sharing kernel
on the native incidence row. Its removal from the complete row costs
at most three physical block widths. -/
namespace BHPT.SmallCore.SafePairs.Native
open ComplementaryFlow

variable {l : Nat}
variable (t : Fin l→Rat) (b : Nat)
local notation "H" => withoutCycle l
local notation "L" => ((l:Rat)*(b:Rat))

def baselineKernel (t : Fin l→Rat) (b : Nat) (i j : Fin l) : Rat :=
  (1:Rat)/2+(t i-t j)/((l:Rat)*(b:Rat))

theorem kernel_unit (m : Rat) (_m0 : 0≤m)
    (gap : ∀ i j,t i-t j≤((1:Rat)/2-m)*L)
    (pos : 0<L) (i j : Fin l) :
    m≤baselineKernel t b i j ∧ baselineKernel t b i j≤1-m := by
  have a := div_le_from_mul pos (gap i j)
  have c : (-(1:Rat)/2+m)*L≤t i-t j := by
    have hh := gap j i
    grind
  have d := le_div_from_mul pos c
  unfold baselineKernel
  exact ⟨by grind,by grind⟩

theorem baseline_unit (m : Rat) (m0 : 0≤m)
    (gap : ∀ i j,t i-t j≤((1:Rat)/2-m)*L)
    (pos : 0<L) :
    (∀ e,0≤loadShare H t L e) ∧ (∀ e,loadShare H t L e≤1) := by
  constructor <;> intro e
  · have h := (kernel_unit t b m m0 gap pos ((H).edges.get e).low ((H).edges.get e).high).1
    exact Rat.le_trans m0 h
  · have h := (kernel_unit t b m m0 gap pos ((H).edges.get e).low ((H).edges.get e).high).2
    exact Rat.le_trans h (by grind)

variable {lo : ∀ e : Fin (withoutCycle l).edges.length,0≤loadShare (withoutCycle l) t ((l:Rat)*(b:Rat)) e}
  {hi : ∀ e : Fin (withoutCycle l).edges.length,loadShare (withoutCycle l) t ((l:Rat)*(b:Rat)) e≤1}

theorem row_kernel (a : Fin ((H).edges.length+(H).edges.length)) :
    (nativeShares H (loadShare H t L) lo hi).incBase a=
      baselineKernel t b ((graphPairs H).incidence.right a) (other (graphPairs H) a) := by
  refine Fin.addCases ?_ ?_ a <;> intro e <;>
    simp only [Shares.incBase,Pairs.incidence,Fin.addCases_left,Fin.addCases_right,graphPairs,other,nativeShares,
      Shares.high,baselineKernel,loadShare]
  · change (1:Rat)-((1:Rat)/2+(t ((H).edges.get e).low-t ((H).edges.get e).high)/L)=
      (1:Rat)/2+(t ((H).edges.get e).high-t ((H).edges.get e).low)/L
    simp only [Rat.div_def]
    grind

theorem baseline_row_kernel (i : Fin l) :
    let S := nativeShares H (loadShare H t L) lo hi
    let r := S.row i
    rowMass r S.incBase=rowMass (r.map (other (graphPairs H))) (baselineKernel t b i) := by
  dsimp only
  unfold rowMass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a am
  have h : (graphPairs H).incidence.right a=i := ((mem_bucket ..).mp am).2
  rw [row_kernel t b (lo:=lo) (hi:=hi),h]
  rfl

theorem baseline_neighbors (i : Fin l) :
    let neighbours := ((nativeShares H (loadShare H t L) lo hi).row i).map (other (graphPairs H))
    neighbours.Nodup ∧ l≤neighbours.length+3 := by
  dsimp only
  constructor
  · apply List.pairwise_map.mpr
    apply ((List.nodup_finRange _).filter _).imp_of_mem
    intro a b am bm ne eq
    have a' := ((mem_bucket ..).mp am).2
    have b' := ((mem_bucket ..).mp bm).2
    exact ne (native_neighbor_inj H (a'.trans b'.symm) eq)
  · rw [List.length_map,row_degree H]
    exact without_cycle_degree i

private theorem affine_full (l0 : 0<l) (b0 : 0<b) (i : Fin l) :
    (b:Rat)*rowMass (List.finRange l) (baselineKernel t b i)=
      (b:Rat)*(l:Rat)/2+t i-rowMass (List.finRange l) t/(l:Rat) := by
  have lp : 0<(l:Rat) := Rat.natCast_pos.mpr l0
  have bp : 0<(b:Rat) := Rat.natCast_pos.mpr b0
  let c := ((l:Rat)*(b:Rat))⁻¹
  have scale : c*((l:Rat)*(b:Rat))=1 :=
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.mul_pos lp bp))
  have one : (l:Rat)⁻¹*(l:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt lp)
  have eq : baselineKernel t b i=
      (fun j => (1:Rat)/2+c*t i+(-c)*t j) := by
    funext j
    unfold baselineKernel c
    simp only [Rat.div_def]
    grind
  rw [eq,rowMass_add,rowMass_const,rowMass_scale,List.length_finRange]
  simp only [Rat.div_def]
  have bc : (b:Rat)*c=(l:Rat)⁻¹ := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ lp
      grind
    · apply Rat.le_of_mul_le_mul_right _ lp
      grind
  grind

theorem baseline_load_distance (l0 : 0<l) (b0 : 0<b) (i : Fin l)
    (fill : ∀ j,0≤baselineKernel t b i j ∧ baselineKernel t b i j≤1) :
    let S := nativeShares H (loadShare H t L) lo hi
    let center := (b:Rat)*(l:Rat)/2+t i-rowMass (List.finRange l) t/(l:Rat)
    center-3*(b:Rat)≤(b:Rat)*rowMass (S.row i) S.incBase ∧
      (b:Rat)*rowMass (S.row i) S.incBase≤center := by
  dsimp only
  let S := nativeShares H (loadShare H t L) lo hi
  let J := (S.row i).map (other (graphPairs H))
  let lost := Hall.without (List.finRange l) J
  have Jnd := (baseline_neighbors t b (lo:=lo) (hi:=hi) i).1
  have least := (baseline_neighbors t b (lo:=lo) (hi:=hi) i).2
  change l≤J.length+3 at least
  have inv : (J++lost).Perm (List.finRange l) :=
    Hall.perm_without (List.nodup_finRange l) Jnd (fun _ _ => List.mem_finRange _)
  have size := inv.length_eq
  rw [List.length_append,List.length_finRange] at size
  have small : lost.length≤3 := by omega
  have num := Rat.natCast_le_natCast.mpr small
  have sum := Nibble.rat_sum_perm inv (baselineKernel t b i)
  change rowMass (J++lost) (baselineKernel t b i)=rowMass (List.finRange l) (baselineKernel t b i) at sum
  unfold rowMass at sum
  rw [List.map_append,List.sum_append] at sum
  change rowMass J (baselineKernel t b i)+rowMass lost (baselineKernel t b i)=rowMass (List.finRange l) (baselineKernel t b i) at sum
  have l0' := rowMass_le lost (fun _ => 0) (baselineKernel t b i) (fun j _ => (fill j).1)
  have l1' := rowMass_le lost (baselineKernel t b i) (fun _ => 1) (fun j _ => (fill j).2)
  rw [rowMass_const,Rat.zero_mul] at l0'
  rw [rowMass_const,Rat.one_mul] at l1'
  have nz := Rat.natCast_nonneg (a:=b)
  have ll := Rat.mul_le_mul_of_nonneg_left l0' nz
  have uu := Rat.mul_le_mul_of_nonneg_left l1' nz
  have ul := Rat.mul_le_mul_of_nonneg_left num nz
  have full := affine_full t b l0 b0 i
  have scaled := congrArg (fun z : Rat => (b:Rat)*z) sum
  rw [←baseline_row_kernel t b (lo:=lo) (hi:=hi) i] at scaled
  grind

end BHPT.SmallCore.SafePairs.Native
