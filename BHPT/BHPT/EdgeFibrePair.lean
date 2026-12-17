module
public import BHPT.EdgeFibreTail

@[expose] public section

/-! The physical edge reads both endpoint labels in the *same*
ordered pin injection. Its conditional drift is left sharp; the
coarse fixed-point bound only prices its variance. -/
namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample PinSample.Meter PinColor Binary
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M) {P : PinArray H} {w : SourceWeights H}
    {y z : Fin v} {a : Rat} {l : Nat}

def PairCover (P : PinArray H) (w : SourceWeights H) (y z : Fin v) (a : Rat) :=
  ∀ h j t,0≤P.read h j t ∧
    P.read h j t ≤ a*(((if t=y then w h j else 0:Nat):Rat)+
                       ((if t=z then w h j else 0:Nat):Rat))

theorem eval_pair (ok : PairCover P w y z a)
    (h : {h//h∈H}) (L : List B.Copy) :
    let b := Block.indexed (B.fibre h) (B.signedCard P h)
    0≤Card.eval b.entries L ∧ Card.eval b.entries L ≤
      a*((B.fixedCredit h (w h) y L:Rat)+(B.fixedCredit h (w h) z L:Rat)) := by
  let V := Card.eval ((List.finRange h.val.pins).map (B.signedCard P h)) L
  change 0≤V ∧ V ≤ _
  unfold V
  rw [Card.eval_position]
  let C (x : Fin v) (j : Fin h.val.pins) : Rat :=
    ((if (L[j.val]?).map (fun k => (B.copyName k).tip)=some x then w h j else 0:Nat):Rat)
  have credit (x : Fin v) :
      (B.fixedCredit h (w h) x L:Rat)=((List.finRange h.val.pins).map (C x)).sum := by
    rw [fixedCredit,Orientation.series_map,cast_sum_nat,List.map_map]
    rfl
  let r (j : Fin h.val.pins) := valueAt j.val (B.signedCard P h j).value L
  have row (j : Fin h.val.pins) : 0≤r j ∧ r j≤a*(C y j+C z j) := by
    simp only [r,C,valueAt,signedCard,Card.value_priced]
    cases e : L[j.val]? with
    | none => simp; grind
    | some k =>
      simpa only [Option.map_some,Option.elim_some,Option.some.injEq] using
        ok h j (B.copyName k).tip
  rw [credit,credit,←rat_sum_map_add,←rat_sum_map_scale]
  refine ⟨?_,rat_sum_map_le _ _ _ (fun j _ => (row j).2)⟩
  have s := rat_sum_map_le (List.finRange h.val.pins) (fun _ => 0) r (fun j _ => (row j).1)
  rwa [rat_sum_const,Rat.mul_zero] at s

theorem pair_receipt (ok : PairCover P w y z a) (a0 : 0≤a)
    (width : ∀ h j,w h j≤l) :
    ∀ b∈B.signedRows P,b.Receipt (a*((l:Rat)+l)) := by
  intro b m
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
  intro L legal
  have step (x : Fin v) : (B.fixedCredit h (w h) x L:Rat)≤(l:Rat) :=
    Rat.natCast_le_natCast.mpr (B.fixed_credit_width h (w h) x L legal l (width h))
  have q := B.eval_pair ok h L
  exact ⟨q.1,Rat.le_trans q.2 (Rat.mul_le_mul_of_nonneg_left (rat_add_le (step y) (step z)) a0)⟩

theorem pair_drift (ok : PairCover P w y z a) :
    B.conditioned P≤a*(B.fixedDrift w y+B.fixedDrift w z) := by
  rw [←B.predicted_signed,Block.predicted,signedRows,List.map_map,
    fixedDrift,fixedDrift,←rat_sum_map_add,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h _
  have s := uniform_mono (B.fibre h).distinct (B.fibre h).enough
    (f:=Card.eval (Block.indexed (B.fibre h) (B.signedCard P h)).entries)
    (g:=fun L => a*((B.fixedCredit h (w h) y L:Rat)+(B.fixedCredit h (w h) z L:Rat)))
    (fun L _ _ _ => (B.eval_pair ok h L).2)
  rw [uniform_scale,uniform_add,show (B.fibre h).need=h.val.pins from rfl,
      B.fixed_credit_mean,B.fixed_credit_mean] at s
  dsimp only [Function.comp_def,Card.center]
  rw [Block.exact_size]
  exact s

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
