module
public import BHPT.PhysicalMeasuredLower
public import BHPT.PhysicalOrdinaryMass

@[expose] public section

/-! The measured degree uses the same signed one-position tariff as
the capacity gate. No additional factor of atom size enters the
banked error; the whole column pays a single capture term. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition TerminalMoments
variable {g v K c w i j : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} {err ζ : Rat}

def measuredDegreeCost (g v k : Nat) (α ρ ζ : Rat) :=
  (g:Rat)*(ζ/20*(v:Rat)) + ρ⁻¹*(ρ⁻¹*α^1)*((2*k:Nat):Rat)

theorem degree_debit_uniform (G : BulkBoard R v c) (cost : D.Costed w v L)
    (param : EdgePrecision w v K i j G.amp G.floor G.μ ζ G.δ G.error G.ε err)
    (k : Nat) (y : Fin v) : G.degreeCost err k y≤measuredDegreeCost g v k G.amp G.floor ζ := by
  have k0 := G.edgePrecision_pos param.positive i
  have small := edge_precision_le G.window.constant G.bank.positive param.positive i
  have m := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))
  have cap := Rat.mul_le_mul_of_nonneg_right m (Rat.natCast_nonneg (a:=v))
  have price (x : Fin g) : G.debit (G.degreeReport x y) err≤ζ/20*(v:Rat) :=
    Rat.le_trans (G.census_debit_independent_bank cost k0 param.tariff param.total
      param.localError param.fence param.fixed x y) cap
  have sum := rat_sum_map_le (List.finRange g) (fun x=>G.debit (G.degreeReport x y) err)
    (fun _ => ζ/20*(v:Rat)) (fun x _=>price x)
  rw [rat_sum_const,List.length_finRange] at sum
  exact rat_add_le sum (Rat.le_refl (a:=G.degreeTicket*((2*k:Nat):Rat)))

def matchedFee (g v w a D₀ old load k gain : Nat) (α δ e η fee : Rat) (C : SColorScale) :=
  ((old+load+load:Nat):Rat)*C.stock⁻¹+(2*C.stock⁻¹/(w:Rat))*(v:Rat) +
  ((6/C.stock)*((a*D₀:Nat):Rat) + fee + (v:Rat)/(gain:Rat) +
    (v:Rat)*(3*δ+(6*α/C.jointFloor)*e) + measuredDegreeCost g v k α C.jointFloor C.ε/(v:Rat)+η*(v:Rat))

def residualFee (g v w a D₀ old load k gain : Nat) (α δ e η fee pinFee : Rat) (C : SColorScale) :=
  3*pinFee*(v:Rat) + matchedFee g v w a D₀ old load k gain α δ e η fee C +
    TerminalDegreeProbe.fee C v δ e

end BHPT.AtomPrep.PinMerge.BulkBoard
