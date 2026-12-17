module
public import BHPT.AtomBulkFinishIncSplit

@[expose] public section

/-! # Signed incident-degree test at a genuine host slot -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def degreeField : B.Field Rat := fun a x => (localDegree (B.job a) x:Rat)
noncomputable def incidence (z : Fin v) : ScoreTable B.job :=
  fun a => incidenceValue (B.job a) z
noncomputable def degreeWatch (z : Fin v) := B.scoreWatch (.column z) (B.incidence z)

theorem degree_coeffs : B.coefficients B.degreeField := by
  intro a x
  unfold degreeField localDegree AtomTemplate.siteWeight
  rw [Rat.natCast_add,Rat.natCast_ofNat]
  have h := Rat.natCast_nonneg (a:=(B.job a).graph.degree (Fin.castAdd _ x))
  constructor <;> grind

theorem degree_tariff {u : Rat} (rate : ((K+1:Nat):Rat)≤u)
    (z : Fin v) : BulkMeter B.job u (B.degreeWatch z) := by
  have u0 := Rat.le_trans Rat.natCast_nonneg rate
  apply score_tariff _ _ _ u0
  intro a x y
  have h := Rat.le_trans (Rat.natCast_le_natCast.mpr
    (Nat.le_trans (List.length_filter_le (l:=(B.job a).graph.edges)
      (p:=fun t => decide (Fin.castAdd _ x=t.low ∨ Fin.castAdd _ x=t.high)))
      (Nat.le_trans (B.job a).edgeBound (Nat.succ_le_succ (R.free_le B.label B.slots B.edges a))))) rate
  have t : (localDegree (B.job a) x:Rat)≤u := h
  have t0 := Rat.natCast_nonneg (a:=localDegree (B.job a) x)
  unfold incidence incidenceValue
  split <;> constructor <;> grind

theorem degree_prediction (z : Fin v) :
    B.scorePrice (B.incidence z)=((List.finRange g).map fun i => B.actual i z B.degreeField).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange z)
    (fun y => B.actual i y B.degreeField))
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  by_cases e : y=z
  · simp only [incidence,incidenceValue,e,ite_true]
    rfl
  rw [ite_eq_right e]
  simp only [actual,total,incidence,incidenceValue,e,ite_false,Rat.zero_mul,
    rat_sum_const,Rat.mul_zero]

end BulkBoard
end BHPT.AtomPrep.PinMerge
