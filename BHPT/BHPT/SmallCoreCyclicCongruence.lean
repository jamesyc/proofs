module
public import BHPT.SmallCoreSafeCycle

@[expose] public section

/-! Choose a single cyclic representative for every row residue.
The predecessor/successor are exactly those of the previously checked
noncycle-pair graph, including the wrap edge. -/
namespace BHPT.SmallCore.SafePairs.Native
variable {l b : Nat}

theorem cyc_pred_succ (i : Fin l) : cycPred (cycSucc i)=i := by
  apply Fin.ext
  have bound := i.isLt
  unfold cycPred cycSucc
  dsimp
  split <;> split <;> omega

theorem cyc_succ_pred (i : Fin l) : cycSucc (cycPred i)=i := by
  apply Fin.ext
  have bound := i.isLt
  unfold cycPred cycSucc
  dsimp
  split <;> split <;> omega

theorem cyc_pred_perm : ((List.finRange l).map cycPred).Perm (List.finRange l) := by
  have nd : ((List.finRange l).map cycPred).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (by
      have h := congrArg cycSucc eq
      simpa only [cyc_succ_pred] using h)) (List.nodup_finRange _)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro x
  exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_map.mpr
    ⟨cycSucc x,List.mem_finRange _,cyc_pred_succ x⟩⟩

theorem cyc_pred_series (a : Fin l→Nat) : Series (fun i => a (cycPred i))=Series a := by
  simpa only [Orientation.series_map,List.map_map,Function.comp_def] using
    (cyc_pred_perm (l:=l)).map a |>.sum_nat

def intSeries (D : Fin l→Int) : Int := ((List.finRange l).map D).sum

private def rowPrefix (D : Fin l→Int) (k : Nat) : Int :=
  (((List.finRange l).map D).take k).sum

private theorem prefix_add (D : Fin l→Int) (i : Fin l) :
    rowPrefix D (i.val+1)=rowPrefix D i.val+D i := by
  unfold rowPrefix
  rw [List.take_succ_eq_append_getElem (by simp only [List.length_map,List.length_finRange]; exact i.isLt),
    List.sum_append,List.sum_singleton]
  simp only [List.getElem_map,List.getElem_finRange]
  rfl

private theorem prefix_full (D : Fin l→Int) : rowPrefix D l=intSeries D := by
  unfold rowPrefix intSeries
  rw [List.take_of_length_le (by simp)]

private theorem prefix_pred_mod (D : Fin l→Int) (total : intSeries D % (b:Int)=0) (i : Fin l) :
    rowPrefix D ((cycPred i).val+1) % (b:Int)=rowPrefix D i.val % (b:Int) := by
  by_cases z : i.val=0
  · have q : (cycPred i).val+1=l := by
      have h := i.isLt
      simp only [cycPred,z,ite_true]
      omega
    rw [z,q,prefix_full,total]
    simp [rowPrefix]
  · have q : (cycPred i).val+1=i.val := by
      simp only [cycPred,z,ite_false]
      omega
    rw [q]

structure CycleChoice (D : Fin l→Int) (b : Nat) where
  first : Fin l→Nat
  short : ∀ i,first i<b
  congruent : ∀ i,((first i:Int)-(first (cycPred i):Int)) % (b:Int)=D i % (b:Int)

def choose_cycle (D : Fin l→Int) (b0 : 0<b)
    (total : intSeries D % (b:Int)=0) : CycleChoice D b := by
  let a (i : Fin l) : Nat := (rowPrefix D (i.val+1) % (b:Int)).toNat
  have bp : (0:Int)<(b:Int) := by omega
  have form (i : Fin l) : (a i:Int)=rowPrefix D (i.val+1) % (b:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨a,fun i => ?_,fun i => ?_⟩
  · have h := Int.emod_lt_of_pos (rowPrefix D (i.val+1)) bp
    rw [←form] at h
    omega
  · rw [form,form,prefix_pred_mod D total i,←Int.sub_emod,prefix_add]
    rw [show rowPrefix D i.val+D i-rowPrefix D i.val=D i by omega]

namespace CycleChoice
variable {D : Fin l→Int} (A : CycleChoice D b)

def debit (i : Fin l) : Nat := A.first i+(b*b-A.first (cycPred i))

theorem first_fits_square (i : Fin l) : A.first i≤b*b := by
  have b0 : 0<b := Nat.zero_lt_of_lt (A.short i)
  have h := Nat.le_mul_of_pos_left b b0
  have apart := A.short i
  omega

theorem debit_two_square (i : Fin l) : A.debit i≤2*(b*b) := by
  unfold debit
  have h := A.first_fits_square i
  omega

theorem total_debit : Series A.debit=l*(b*b) := by
  unfold debit
  rw [series_add]
  have comp : Series (fun i => b*b-A.first (cycPred i))+Series (fun i => A.first (cycPred i))=
      l*(b*b) := by
    rw [←series_add,←series_const l (b*b)]
    apply congrArg Series
    funext i
    have h := A.first_fits_square (cycPred i)
    omega
  rw [cyc_pred_series] at comp
  omega

theorem debit_congruent (i : Fin l) : (A.debit i:Int) % (b:Int)=D i % (b:Int) := by
  unfold debit
  rw [Int.natCast_add,Int.natCast_sub (A.first_fits_square (cycPred i))]
  have eq : (A.first i:Int)-((A.first (cycPred i):Nat):Int)+((b*b:Nat):Int)=
      (A.first i:Int)+(((b*b:Nat):Int)-(A.first (cycPred i):Int)) := by omega
  rw [←eq,Int.natCast_mul,Int.add_emod]
  simp only [Int.mul_emod_right,Int.add_zero,Int.emod_emod]
  exact A.congruent i

end CycleChoice
end BHPT.SmallCore.SafePairs.Native
