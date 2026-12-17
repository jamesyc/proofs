module
public import BHPT.AtomBulkFinishInside

@[expose] public section

/-! # Applying the source ledger to every internal edge

The census uses one genuine double cylinder for each child. A
root has no parent role and is weighted by zero; this convention
also handles a one-letter atom without requiring a second letter.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

open scoped Classical in
noncomputable def edgePrice (i : Fin g) (y z : Fin v) : Rat :=
  if (B.sparse.ground B.bank.roster B.reach).common i [y,z] then
    edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z *
      (slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y *
       slotFactor B.paint B.status B.tape B.ink.ordinarySlot i z)
  else 0

noncomputable def path (a) (x : B.Idx a) (y z : Fin v) : B.Entry a :=
  if h : x.val+1<(B.job a).free then
    let L := B.cell a
    BulkDemand.two L _ B.status B.tape B.supply _ (L.root.trunk_mem x h)
      (L.root.trunk_inside x h) y z
  else BulkDemand.one (B.cell a) _ B.status B.tape B.supply x y

noncomputable def inner (i : Fin g) (y z : Fin v) : BulkReport B i where
  targets := [y,z]
  item a x := B.path a x y z
  weight a x := if x.val+1<(B.job a).free then 1 else 0
  width a x := if x.val+1<(B.job a).free then 1 else 0
  small a x := by
    split
    · exact Nat.le_add_right _ _
    exact Nat.zero_le _
  bounded a x := by
    split <;> simp only [Rat.natCast_ofNat] <;> constructor <;> grind
  factor := B.edgePrice i y z
  height := B.floor⁻¹ * (B.floor⁻¹ * B.floor⁻¹)
  pos := by
    have h := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
    exact Rat.mul_nonneg h (Rat.mul_nonneg h h)
  caps := by
    intro a x w
    have r : x.val+1<(B.job a).free := by split at w <;> grind
    rw [path,dite_eq_left r]
    let R := (B.cell a).root
    exact ⟨(double_size _ _ _ y z (R.trunkEdge x r).property (R.trunk_inside x r)).2,rfl⟩
  equal := by
    classical
    intro a m x w
    have r : x.val+1<(B.job a).free := by split at w <;> grind
    rw [path,dite_eq_left r,BulkDemand.multiplier]
    let R := (B.cell a).root
    dsimp only [BulkDemand.two]
    let t := R.trunkEdge x r
    have eq := (double_size _ t.low.val t.high.val y z t.property (R.trunk_inside x r)).2
    simp only [t,R] at eq
    simp only [eq]
    exact congrArg (fun j => B.edgePrice j y z) (B.here m)

theorem inner_positive (i : Fin g) (y z : Fin v) : (B.inner i y z).Positive := by
  intro a _ x
  dsimp only [inner]
  split <;> decide

theorem exceptional_arity (i : Fin g) (y z : Fin v) :
    B.volume i (B.inner i y z).exception ≤ R.exceptionCost B.label B.slots B.edges i := by
  classical
  rw [volume,AtomDecomposition.atGuest,vertices,Tariff.filter]
  apply DegreeLedger.sum_map_le
  intro a _
  by_cases d : D.here i a
  · have gi : (R.table B.label B.slots B.edges a).guest=i := d
    simp only [decide_eq_true_eq,d,gi,ite_true,true_and]
    rw [←B.shape]
    apply Nat.le_trans _ ((B.cell a).root.exception_debit (R.ExceptionalPrimary a))
    rw [←(B.cell a).root.inside_nat]
    apply DegreeLedger.sum_map_le
    intro x _
    change (if (B.path a x y z).live (R.ExceptionalPrimary a) then 0
      else if x.val+1<(B.job a).free then 1 else 0)≤_
    by_cases h : x.val+1<(B.job a).free
    · rw [ite_eq_left h,dite_eq_left h]
      by_cases live : (B.path a x y z).live (R.ExceptionalPrimary a)
      · rw [ite_eq_left live]; exact Nat.zero_le _
      rw [ite_eq_right live]
      rw [path,dite_eq_left h] at live
      dsimp only [BulkDemand.live,BulkDemand.two] at live
      split <;> grind
    rw [ite_eq_right h,dite_eq_right h]; simp
  simp only [decide_eq_true_eq,d,ite_false]
  exact Nat.zero_le _

noncomputable def directed (i : Fin g) (y z : Fin v) : Rat :=
  ((D.atGuest i).map fun a => ((B.job a).inside.map fun t =>
    (B.program.menu a).arc B.status B.tape t y z).sum).sum

theorem internal_observed (i : Fin g) (y z : Fin v) :
    (B.inner i y z).observed=(v:Rat)^2*B.directed i y z := by
  rw [BulkReport.observed,total,directed,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←(B.cell a).root.inside_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only [inner]
  by_cases h : x.val+1<(B.job a).free
  · let t := (B.cell a).root.trunkEdge x h
    have n := (B.cell a).root.trunk_inside x h
    rw [ite_eq_left h,Rat.one_mul,dite_eq_left h,path,dite_eq_left h]
    dsimp only [BulkDemand.actual,BulkDemand.two]
    have eq := (double_size _ t.low.val t.high.val y z t.property n).2
    dsimp only [t] at eq
    rw [eq,BulkMenu.arc,edgeWord,dite_eq_left n]
    rfl
  rw [ite_eq_right h,Rat.zero_mul,dite_eq_right h,Rat.mul_zero]

theorem directed_cap (i : Fin g) (y z : Fin v) (cost : D.Costed w N limit)
    (within : (F i).order≤N) :
    let T := B.inner i y z
    (v:Rat)^2*B.directed i y z ≤ B.edgePrice i y z*(T.goal+T.delivered) +
       (BulkReport.error B*((3*N:Nat):Rat)+T.surcharge*(R.exceptionCost B.label B.slots B.edges i:Rat)) := by
  intro T
  have bound := (T.controlled cost within _ _ (B.exceptional_arity i y z)
    (Nat.le_refl _)).upper (B.inner_positive i y z)
  rw [←B.internal_observed]
  exact (show ∀ a b p : Rat,a-b≤p→a≤b+p by intros;grind) _ _ _ bound

end BulkBoard
end BHPT.AtomPrep.PinMerge
