module
public import BHPT.SolPinOneHit
public import BHPT.AtomDecompVwatch

@[expose] public section

namespace BHPT.AtomPrep.PinSample
open Coins Nibble TerminalMoments Meter
variable {α : Type} [DecidableEq α]

/-- A row compressed analytically to one draw from a finite list of
possible values. The only actual sample remains the original row. -/
structure OneHitRow (α : Type) [DecidableEq α] where
  original : Fibre α
  value : List α→Rat
  palette : List Rat
  nonempty : palette≠[]
  unit : ∀ x∈palette,Box x 1
  law : ∀ f : Rat→Rat,takeMean original.bank original.need (fun L=>f (value L))=
    (palette.length:Rat)⁻¹*(palette.map f).sum

namespace OneHitRow

noncomputable def atCopy (S : Fibre α) (x : α) (w : Fin S.need→Rat) (ok : ∀ j,Box (w j) 1)
    (xS : x∈S.bank) : OneHitRow α where
  original := S
  value L := ((List.finRange S.need).map fun j=>if L[j.val]?=some x then w j else 0).sum
  palette := ((List.finRange S.need).map w)++List.replicate (S.bank.length-S.need) 0
  nonempty := by
    intro e
    have h := congrArg List.length e
    simp only [List.length_append,List.length_map,List.length_finRange,List.length_replicate,List.length_nil] at h
    have p := List.length_pos_of_mem xS
    omega
  unit r m := by
    rcases List.mem_append.mp m with a|a
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
      exact ok j
    · have e := (List.mem_replicate.mp a).2
      subst r
      exact ⟨by decide,by decide⟩
  law f := by
    rw [one_hit_pushforward S.bank S.need S.distinct S.enough x xS w f]
    simp only [List.length_append,List.length_map,List.length_finRange,List.length_replicate,
      Nat.add_sub_of_le S.enough,List.map_append,List.map_map,Function.comp_def,List.sum_append,
      List.map_replicate]
    rw [rat_sum_map_sub,rat_sum_const,List.length_finRange]
    have ne := Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_of_mem xS))
    have iv := Rat.inv_mul_cancel (S.bank.length:Rat) ne
    have rep (n : Nat) : (List.replicate n (f 0)).sum=(n:Rat)*f 0 := by
      induction n with
      | zero => simp only [List.replicate_zero,List.sum_nil,Rat.natCast_ofNat,Rat.zero_mul]
      | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]; grind
    have split : ((S.bank.length-S.need:Nat):Rat)=(S.bank.length:Rat)-(S.need:Rat) := by
      have h := congrArg (fun n:Nat=>(n:Rat)) (show S.need+(S.bank.length-S.need)=S.bank.length by have b:=S.enough;omega)
      rw [Rat.natCast_add] at h
      grind
    rw [rep,split]
    grind

def zero (S : Fibre α) : OneHitRow α where
  original := S
  value _ := 0
  palette := [0]
  nonempty := by simp
  unit x m := by rw [List.mem_singleton.mp m]; exact ⟨by decide,by decide⟩
  law f := by
    rw [uniform_const]
    change f 0=(1:Rat)⁻¹*(f 0+0)
    have e := Rat.inv_mul_cancel (1:Rat) (by decide)
    rw [Rat.mul_one] at e
    rw [e,Rat.one_mul,Rat.add_zero]

def indexed (S : OneHitRow α) : Fibre Nat where
  bank := List.range S.palette.length
  need := 1
  distinct := List.nodup_range
  enough := by rw [List.length_range]; exact List.length_pos_iff.mpr S.nonempty

def onIndex (S : OneHitRow α) (j : Nat) :=
  (S.palette[j]?).getD 0

theorem index_unit (S : OneHitRow α) (j : Nat) : Box (S.onIndex j) 1 := by
  unfold onIndex
  cases h : S.palette[j]? with
  | none => exact ⟨by decide,by decide⟩
  | some x => exact S.unit x (List.mem_iff_getElem?.mpr ⟨j,h⟩)

def indexRead (S : OneHitRow α) (L : List Nat) : Rat :=
  L.head?.elim 0 S.onIndex

theorem virtual_law (S : OneHitRow α) (f : Rat→Rat) :
    takeMean S.indexed.bank S.indexed.need (fun L=>f (S.indexRead L))=
      takeMean S.original.bank S.original.need (fun L=>f (S.value L)) := by
  rw [S.law]
  have pos : 0<S.palette.length := List.length_pos_iff.mpr S.nonempty
  change takeMean (List.range S.palette.length) 1 (fun L=>f (S.indexRead L))=_
  have no : List.range S.palette.length≠[] := by
    intro e
    have n := congrArg List.length e
    rw [List.length_range,List.length_nil] at n
    omega
  rw [prefix_round _ 0 _ no]
  simp only [takeMean,indexRead,List.head?_cons,Option.elim_some,List.length_range]
  apply congrArg ((S.palette.length:Rat)⁻¹*·)
  apply congrArg List.sum
  have q : (List.range S.palette.length).map S.onIndex=S.palette := by
    apply List.ext_getElem (by simp)
    intro k hk h
    simp only [List.getElem_map,List.getElem_range,onIndex,List.getElem?_eq_getElem h,Option.getD_some]
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) q

end OneHitRow
end BHPT.AtomPrep.PinSample
