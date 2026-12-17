module
public import BHPT.AtomDecompARroles

@[expose] public section

/-! The full positive ideal law needed by the S endgame, on its
actual indexed list of requests, with fixed coefficient scale. -/
namespace BHPT.AtomPrep.PinMerge.TipPlan
open Coins Nibble Binary TerminalMoments PinColor
variable {m v g n : Nat} {B : NativeBank v g} {C : SColorScale}
    {a b M : Rat} (L : TipPlan m v g) (P : TerminalRoster m v g)
    (T : SColorTargets B C) (far : Directed v→Bool)

theorem ideal (same : P.guest=L.guest) (ok : L.Valid b M) (b0 : 0<b) (b1 : b≤1)
    (m1 : 1≤M) (full : L.UniformFlux T)
    (order : v=2*n+1) (nonzero : 0<m)
    (amount : (m:Rat)=C.leaf*(n:Rat)*(v:Rat))
    (a0 : 0<a) (low : a≤C.leaf) (base : C.δ≤b) (goals : T.terminal=L.target) :
    IdealTerminalLaw P.queue (L.posted P T far) (L.leaf P)
      (floor a C.δ C.κ M) (C.κ/20) := by
  let c := floor a C.δ C.κ M
  have minL : c≤a*C.δ := lower_min_left _ _
  have minR : c≤C.κ/20 := Rat.le_trans (lower_min_right _ _) (lower_min_left _ _)
  have a1 := Rat.le_trans low (Rat.le_trans C.leaf_le C.stock_le)
  have l := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt C.δ0)
  rw [Rat.one_mul] at l
  have cb := Rat.le_trans minL (Rat.le_trans l base)
  have u : 2*M≤c⁻¹ := floor_inverse a0 C.δ0 C.κ0 m1
  have one : 1≤c⁻¹ := Rat.le_trans (by grind) u
  constructor
  · intro q y z
    have r := (L.recovered P ok b0 b1 m1 q y z).2
    exact ⟨Rat.le_trans cb r.1,Rat.le_trans r.2 u⟩
  · intro q y
    have r := (L.recovered P ok b0 b1 m1 q y y).1
    exact ⟨Rat.le_trans cb r.1,Rat.le_trans r.2 u⟩
  · intro y z
    have r := physical_at T a0 low y z
    exact ⟨Rat.le_trans minL r.1,Rat.le_trans r.2 one⟩
  · intro i z
    have r := T.terminal_nonneg i z
    exact ⟨Rat.le_trans minR (show C.κ/20≤gate T i z by unfold gate; grind),
      Rat.le_trans (terminal_le T i z).2 one⟩
  · exact fun q => (L.recover P q).row_sum
  · exact fun q => (L.recover P q).col_sum
  · exact L.density_symm T full nonzero
  · exact fun y z _ => L.count_flux T P far full order amount y z
  · intro i z
    rw [L.slot_target P same,←goals]
    rfl
  · intro i z
    rw [L.slot_target P same,←goals]
    exact ⟨T.terminal_nonneg i z,(terminal_le T i z).1⟩

end BHPT.AtomPrep.PinMerge.TipPlan
