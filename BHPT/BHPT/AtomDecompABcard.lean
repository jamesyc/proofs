module
public import BHPT.AtomDecompAAmenu

@[expose] public section

/-! Register only a static, unlabelled pulse. No witness for an
admissible labelled report is needed when this card is prepared.
Arbitrary off-bank values, even if too large, are harmless. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble Coins PinMerge
variable {g v K t N k : Nat} {F : Family g} {U : AtomDecomposition F K}
    {L : Fin g→Nat} {z C : Rat}

structure PinCard (F : Family g) (v : Nat) where
  guest : Fin g
  raw : Fin (F guest).order → Fin v → Rat

namespace PinCard
variable (q : PinCard F v)

def liftRow (n : Nat) : Scaffold.Coefficient F v := fun i a u =>
  if h : i=q.guest then (n:Rat)⁻¹*q.raw (h ▸ a) u else 0

open scoped Classical in
noncomputable def clip (U : AtomDecomposition F K) (N : Nat) (C : Rat) :
    Scaffold.Coefficient F v := fun i a u =>
  if Box (q.liftRow N i a u) ((U.fixedTest i [] a:Rat)*(C/(N:Rat))) then
    q.liftRow N i a u else 0

noncomputable def fee (U : AtomDecomposition F K) (N : Nat) (C : Rat) :=
  oneTest q.guest (q.clip U N C)

theorem limited (pos : 0<N) (p : 0≤C) :
    Dominated (q.clip U N C) (U.tariff []) (C/(N:Rat)) := by
  constructor
  intro i a u
  unfold clip
  split
  next good => exact good
  next =>
    have r := Rat.mul_nonneg (Rat.natCast_nonneg (a := U.tariff [] i a)) (ratio_nonneg p pos)
    exact ⟨by grind,r⟩

noncomputable def submit (ready : U.Ready L t N k z C) :
    U.Commission N k z (q.fee U N C) :=
  ready.quote (.guest q.guest) _ (q.limited ready.pos ready.nonneg)

theorem fee_at {i : Fin g} (a : Fin (F i).order) (u : Fin v)
    (b : Scaffold.Coefficient F v) (price : Dominated b (U.tariff []) (C/(N:Rat)))
    (hit : q.liftRow N i a u=b i a u) :
    q.fee U N C i a u=b i a u := by
  have ok : Box (q.liftRow N i a u) ((U.fixedTest i [] a:Rat)*(C/(N:Rat))) := by
    rw [hit]; exact price.column i a u
  rw [fee,oneTest]
  split
  · rw [clip,ite_eq_left ok,hit]
  next ne =>
    rw [←hit,liftRow,dite_eq_right ne]

end PinCard
end BHPT.AtomPrep.AtomDecomposition
