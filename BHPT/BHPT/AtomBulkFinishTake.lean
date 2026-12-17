module
public import BHPT.AtomBulkFinishDrift

@[expose] public section

/-! # Restrict a signed observation to a static subset

The mask is imposed *before* the predecessor draw. No budget increases,
and neither the charged source nor the normalization of a surviving
item changes. In particular this works for the unmarked internal edges
when some terminal leaves have prescribed uniform transitions. -/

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

namespace BulkReport
variable (T : BulkReport B i) (J : B.Field Bool)

noncomputable def take : BulkReport B i where
  targets := T.targets
  item := T.item
  weight a x := if J a x then T.weight a x else 0
  width a x := if J a x then T.width a x else 0
  small a x := by split; exact T.small _ _; exact Nat.zero_le _
  bounded a x := by
    split
    · exact T.bounded _ _
    rw [Rat.natCast_ofNat]
    exact ⟨by rw [Rat.neg_zero]; exact Rat.le_refl,Rat.le_refl⟩
  factor := T.factor
  height := T.height
  pos := T.pos
  caps a x nz := T.caps a x (fun e => nz (by rw [e];simp))
  equal a h x nz := T.equal a h x (fun e => nz (by rw [e];simp))

theorem take_smaller (a) (x : B.Idx a) : (T.take J).width a x≤T.width a x := by
  dsimp only [take]; split; exact Nat.le_refl _; exact Nat.zero_le _

theorem take_pos (P : T.Positive) : (T.take J).Positive := by
  intro a m x
  dsimp only [take]
  split; exact P a m x; exact Rat.le_refl

open scoped Classical in
theorem take_exception :
    B.volume i (T.take J).exception≤B.volume i T.exception := by
  apply DegreeLedger.sum_map_le
  intro a _
  apply DegreeLedger.sum_map_le
  intro x _
  unfold exception
  change (if (T.item a x).live (R.ExceptionalPrimary a) then 0 else (T.take J).width a x) ≤ _
  split
  · exact Nat.le_refl _
  exact T.take_smaller J a x

open scoped Classical in
theorem take_omitted :
    B.volume i (T.take J).omitted≤B.volume i T.omitted := by
  apply DegreeLedger.sum_map_le
  intro a _
  apply DegreeLedger.sum_map_le
  intro x _
  unfold omitted
  change (if (T.item a x).past (B.prior a) ∧ (T.item a x).future then 0 else (T.take J).width a x) ≤ _
  split
  · exact Nat.le_refl _
  exact T.take_smaller J a x

theorem take_unmasked (a) (x : B.Idx a) (u : Fin v) :
    (T.take J).unmasked a x u=if J a x then T.unmasked a x u else 0 := by
  dsimp only [unmasked,take]
  split; rfl; exact Rat.zero_mul _

end BulkReport

namespace BulkSeed

abbrev Cut (R : D.Expansion) (v : Nat) :=
  (z : Fin v)→(a : Fin D.jobs.length)→Site (R:=R) z a→Bool

noncomputable def atCut (S : BulkSeed R v c) (J : Cut R v) (i : Fin g)
    (y z : Fin v) : BulkPulse D i v :=
  S.load i z [y,z] (fun a x u => if J z a x then S.corner y z a x u else 0)

end BulkSeed

namespace BulkBoard
variable (B : BulkBoard R v c)

theorem edge_unmasked (i : Fin g) (y z : Fin v) :
    (B.inner i y z).unmasked=B.seed.corner y z := by
  funext a x u
  rw [BulkReport.unmasked,B.precompute]
  dsimp only [inner]
  by_cases h : x.val+1<(B.job a).free
  · rw [ite_eq_left h,Rat.one_mul,path,dite_eq_left h]
    dsimp only [BulkDemand.two]
    simp only [B.shape]
    unfold BulkSeed.corner
    split
    · rfl
    exact False.elim ((by assumption : ¬x.val+1<(BulkSeed.emptyRow (R:=R) z a).free) h)
  rw [ite_eq_right h,Rat.zero_mul]
  unfold BulkSeed.corner
  split
  · rename_i k;exact False.elim (h k)
  rfl

theorem edge_take_static (J : BulkSeed.Cut R v) (i : Fin g) (y z : Fin v) :
    ((B.inner i y z).take (J z)).pulse=B.seed.atCut J i y z := by
  have cut : ((B.inner i y z).take (J z)).unmasked=
      fun a x u => if J z a x then B.seed.corner y z a x u else 0 := by
    funext a x u
    refine ((B.inner i y z).take_unmasked (J z) a x u).trans ?_
    exact congrArg (fun f : (a : Fin D.jobs.length)→B.Idx a→Fin v→Rat =>
      if J z a x then f a x u else 0) (B.edge_unmasked i y z)
  unfold BulkReport.pulse
  rw [cut]
  rfl

end BulkBoard
end BHPT.AtomPrep.PinMerge
