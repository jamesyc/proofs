module
public import BHPT.AtomBulkFinishReadout

@[expose] public section

/-! # The slot and degree-role census, including signed coefficients

The multiplier is precisely the clipped normal-slot indicator on the
common paint. The two-sided error charges a true missing-site invoice.
The upper bound used for capacity does not require that invoice. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def program : BulkProgram B.job B.paint :=
  ⟨fun a => (B.cell a).book false⟩

open scoped Classical in
noncomputable def slotPrice (i : Fin g) (y : Fin v) : Rat :=
  if (B.sparse.ground B.bank.roster B.reach).common i [y]
    then slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y else 0

def coefficients (q : B.Field Rat) :=
  ∀ a x,Box (q a x) ((B.job a).siteWeight x:Rat)

noncomputable def census (i : Fin g) (y : Fin v) (q : B.Field Rat)
    (ok : B.coefficients q) : BulkReport B i where
  targets := [y]
  item a x := BulkDemand.one (B.cell a) _ B.status B.tape B.supply x y
  weight := q
  width a x := (B.job a).siteWeight x
  small _ _ := Nat.le_refl _
  bounded := ok
  factor := B.slotPrice i y
  height := B.floor⁻¹
  pos := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
  caps _ x _ := ⟨(single_size _ _ y x.isLt).2,rfl⟩
  equal := by
    classical
    intro a m x _
    have g : (B.job a).guest=i := B.here m
    unfold BulkDemand.multiplier slotPrice
    dsimp only [BulkDemand.one]
    simp only [(single_size _ _ y x.isLt).2]
    exact congrArg (fun j => if (B.sparse.ground B.bank.roster B.reach).common j [y]
        then slotFactor B.paint B.status B.tape B.ink.ordinarySlot j y else 0) g

noncomputable def ideal (i : Fin g) (y : Fin v) (q : B.Field Rat) : Rat :=
  B.total i fun a x => q a x *
    ((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials x.val)).first y

noncomputable def actual (i : Fin g) (y : Fin v) (q : B.Field Rat) : Rat :=
  B.total i fun a x => q a x*(B.program.menu a).role B.status B.tape x y

variable (i : Fin g) (y : Fin v) (q : B.Field Rat) (ok : B.coefficients q)
theorem predicted : (B.census i y q ok).goal=B.ideal i y q := by
  apply congrArg (B.total i)
  funext a x
  exact congrArg (q a x * ·) (unitAverage_single (B.cell a).root (B.cell a).trials x y)

theorem measured : (B.census i y q ok).observed=(v:Rat)*B.actual i y q := by
  rw [BulkReport.observed,actual,←B.scalar]
  apply congrArg (B.total i)
  funext a x
  change q a x*((v:Rat)^(pins (single (B.job a).free x.val y)).length*
    (B.program.menu a).role B.status B.tape x y)=_
  rw [(single_size _ _ y x.isLt).2,List.length_singleton,Rat.pow_one]
  grind

theorem exceptional :
    B.volume i (B.census i y q ok).exception=R.exceptionCost B.label B.slots B.edges i := by
  classical
  rw [volume,AtomDecomposition.atGuest,vertices,Tariff.filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [decide_eq_true_eq]
  by_cases h : D.here i a
  · rw [ite_eq_left h]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    have gi : (R.table B.label B.slots B.edges a).guest=i := h
    unfold BulkReport.exception BulkDemand.live
    dsimp only [census,BulkDemand.one]
    simp only [B.shape]
    simp only [gi,true_and]
    split <;> split <;> first | rfl | grind
  rw [ite_eq_right h]
  have gi : (R.table B.label B.slots B.edges a).guest≠i := h
  simp only [gi,false_and,ite_false,DegreeLedger.sum_map_const,Nat.zero_mul]

theorem exception_budget (cost : D.Costed w N limit) :
    w*B.volume i (B.census i y q ok).exception≤N := by
  rw [B.exceptional]
  exact R.budget B.label B.slots B.edges cost i

theorem signed_census (cost : D.Costed w N limit) (within : (F i).order≤N) :
    let T := B.census i y q ok
    BulkDeviation ((v:Rat)*B.actual i y q-B.slotPrice i y*(B.ideal i y q+T.delivered))
      (BulkReport.error B*((3*N:Nat):Rat)+T.surcharge*(R.exceptionCost B.label B.slots B.edges i:Rat))
      (T.ticket*(B.volume i T.omitted:Rat)) (∀ a∈D.atGuest i,∀ x,0≤q a x) := by
  intro T
  have h := T.controlled cost within _ _ (Nat.le_of_eq (B.exceptional i y q ok)) (Nat.le_refl _)
  rw [show T.observed=_ from B.measured i y q ok, show T.goal=_ from B.predicted i y q ok] at h
  exact h

end BulkBoard
end BHPT.AtomPrep.PinMerge
