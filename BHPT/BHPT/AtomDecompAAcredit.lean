module
public import BHPT.AtomDecompAArate

@[expose] public section

/-! Turn one concrete signed report into its one-guest menu entry.
The natural payment unit is N, not the observed bank length. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble AtomDecomposition Decomp
variable {v g c K w N e : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit L : Fin g→Nat} {C z : Rat}
    {B : BulkBoard R v c} (T : BulkReport B i)

noncomputable def scaledRow (n : Nat) : Scaffold.Coefficient F v := fun j a y =>
  if h : j=i then (n:Rat)⁻¹*T.post (h ▸ a) y else 0

theorem own_rate (n : Nat) (a : Fin (F i).order) :
    T.scaledRow n i a = fun y => (n:Rat)⁻¹*T.post a y := by
  funext y
  simp only [scaledRow,dite_true]

theorem other_rate (n : Nat) {j} (h : j≠i) (a : Fin (F j).order) :
    T.scaledRow n j a = fun _ => 0 := by
  funext y
  simp only [scaledRow,dite_eq_right h]

theorem one_guest (n : Nat) : oneTest i (T.scaledRow n)=T.scaledRow n := by
  funext j a y
  by_cases h : j=i
  · exact ite_eq_left h
  rw [oneTest,ite_eq_right h,T.other_rate n h]

theorem scale_box {k n : Nat} {x a b : Rat} (p : 0<n)
    (small : Box x ((k:Rat)*a)) (le : a≤b) :
    Box ((n:Rat)⁻¹*x) ((k:Rat)*(b/(n:Rat))) := by
  have pos : 0≤(n:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr p))
  have hb := small.weaken (Rat.mul_le_mul_of_nonneg_left le Rat.natCast_nonneg)
  have q : Box (n:Rat)⁻¹ (n:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  rw [Rat.div_def,←Rat.mul_assoc,Rat.mul_comm]
  exact hb.mul q

variable (ready : U.Ready L w N e z C)
    (cost : D.Costed w N limit) (crop : D.Recrop U) (bound : T.peak≤C)

include cost crop bound ready in
theorem rated : Dominated (T.scaledRow N) (U.tariff []) (C/(N:Rat)) := by
  constructor
  intro j a y
  by_cases h : j=i
  · subst j
    rw [T.own_rate]
    exact scale_box ready.pos (T.original_cap cost crop a y) bound
  rw [T.other_rate _ h]
  have v0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := U.tariff [] j a))
    (ratio_nonneg ready.nonneg ready.pos)
  exact ⟨by grind,v0⟩

noncomputable def issued (ready : U.Ready L w N e z C)
    (cost : D.Costed w N limit) (crop : D.Recrop U) (bound : T.peak≤C) :
    U.Commission N e z (T.scaledRow N) := by
  rw [←T.one_guest N]
  exact ready.quote (.guest i) (T.scaledRow N) (T.rated ready cost crop bound)

theorem actual_rate (ready : U.Ready L w N e z C) :
    U.RowPrice (atOne i (U.tariff [])) N N (5*K) 6 :=
  guest_price ready.original ready.fits ready.nohub ready.pos ready.bounded
    (scale_at_cutoff w K N ready.positive (Nat.le_trans (Nat.le_max_left _ _) ready.big)).sparse i

end BHPT.AtomPrep.PinMerge.BulkReport
