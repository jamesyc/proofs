module
public import BHPT.AtomBulkFinishReceipt

@[expose] public section

/-! # Two-sided physical companion test, including dynamically
ignored predecessors. Charge either fixed name, never a product
of two unbounded query lists. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c}
namespace BulkBoard
open AtomDecomposition.Expansion
variable (B : BulkBoard R v c)

theorem loss_pair (early : B.Earlier) (T : BulkReport B i) (y z : Fin v)
    (two : T.targets=[y,z]) :
    B.volume i T.omitted ≤ B.lost i y+B.lost i z := by
  unfold lost lostWeight
  rw [←Graph.sum_map_add]
  apply DegreeLedger.sum_map_le
  intro a ma
  have all : ((List.finRange _).map (T.omitted a)).sum≤(B.job a).rowWeight := by
    apply DegreeLedger.sum_map_le
    intro x _
    rw [BulkReport.omitted]
    split
    · exact Nat.zero_le _
    exact T.small _ _
  by_cases yhit : R.lost i (B.label i) (nearAt B.ground) y a
  · rw [ite_eq_left yhit]
    exact Nat.le_trans all (Nat.le_add_right _ _)
  rw [ite_eq_right yhit,Nat.zero_add]
  by_cases zhit : R.lost i (B.label i) (nearAt B.ground) z a
  · rw [ite_eq_left zhit]
    exact all
  rw [ite_eq_right zhit]
  have gi : (D.job a).1=i := B.here ma
  have zero (x : B.Idx a) : T.omitted a x=0 := by
    rw [BulkReport.omitted]
    split
    · rfl
    rename_i h
    apply Classical.byContradiction
    intro nz
    rw [show B.prior=R.prior B.label from early] at h
    obtain ⟨t,m,w⟩ := R.native_miss B.label B.slots B.edges (T.item a x) (B.shape a) h
    rw [(T.caps a x nz).1,two,List.mem_cons,List.mem_singleton] at m
    rcases m with e|e
    · subst t; exact yhit (gi ▸ w)
    · subst t; exact zhit (gi ▸ w)
  rw [show T.omitted a=(fun _ => 0) from funext zero,DegreeLedger.sum_map_const,Nat.zero_mul]
  exact Nat.le_refl _

theorem sliced_ledger (J : B.Field Bool)
    (early : B.Earlier) (cost : D.Costed w v limit) (within : (F i).order≤v)
    {e : Rat} (y z : Fin v) (paid : ((B.inner i y z).take J).Banked e) :
    let T := (B.inner i y z).take J
    BulkDeviation (T.observed-B.edgePrice i y z*T.goal) (B.debit (B.inner i y z) e)
      ((B.inner i y z).ticket*((B.lost i y+B.lost i z:Nat):Rat)) True := by
  intro T
  have ex := Nat.le_trans ((B.inner i y z).take_exception J) (B.exceptional_arity i y z)
  have pair := B.loss_pair early T y z rfl
  exact (T.discharge cost within paid _ _ ex pair).weaken Rat.le_refl Rat.le_refl
    (fun _ => (B.inner i y z).take_pos J (B.inner_positive i y z))

theorem inside_signed (early : B.Earlier) (cost : D.Costed w v limit) (within : (F i).order≤v)
    {e : Rat} (y z : Fin v) (paid : (B.inner i y z).Banked e) :
    let T := B.inner i y z
    BulkDeviation ((v:Rat)^2*B.directed i y z-B.edgePrice i y z*T.goal)
      (B.debit T e) (T.ticket*((B.lost i y+B.lost i z:Nat):Rat)) True := by
  intro T
  rw [←B.internal_observed]
  exact (T.discharge cost within paid _ _ (B.exceptional_arity i y z)
    (B.loss_pair early T y z rfl)).weaken Rat.le_refl Rat.le_refl (fun _ => B.inner_positive i y z)

end BulkBoard
end BHPT.AtomPrep.PinMerge
