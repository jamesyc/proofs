module
public import BHPT.PhysicalBanked

@[expose] public section

/-! The slot ledger spends exactly the same single-position debit as
the physical ledger. Only finite-register accuracy depends on K; the
signed anchor/pin error uses the fixed bank margin. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {g v K c w J A : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} {err κ ζ : Rat}

theorem edge_precision_le {α ρ : Rat} (α1 : 1≤α) (ρ0 : 0<ρ)
    (p : 0<ζ) (A : Nat) : edgePrecision ζ α ρ A≤ζ := by
  have q := doubleFactor_pos α1 ρ0
  have a := Rat.natCast_nonneg (a:=A)
  have den : 1≤1+doubleFactor α ρ+(A:Rat) := by grind only
  have pos : 0<1+doubleFactor α ρ+(A:Rat) := by grind only
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [edgePrecision,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have b := Rat.mul_le_mul_of_nonneg_left den (Rat.le_of_lt p)
  rwa [Rat.mul_one] at b

theorem room_of_edge_precision (B : BulkBoard R v c) (cost : D.Costed w v L)
    (param : EdgePrecision w v K A J B.amp B.floor B.μ ζ B.δ B.error B.ε err)
    (gap : ζ≤κ) (i : Fin g) (y : Fin v)
    (lead : B.slotPrice i y*B.ideal i y (fun _ _ => 1)≤(1-κ/20)*(v:Rat)) :
    B.room err i y≤(v:Rat) := by
  have k0 := B.edgePrecision_pos param.positive A
  have small := Rat.le_trans (edge_precision_le B.window.constant B.bank.positive param.positive A) gap
  have price := B.census_debit_independent_bank cost k0 param.tariff param.total
    param.localError param.fence param.fixed i y
  have m := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))
  have cap := Rat.mul_le_mul_of_nonneg_right m (Rat.natCast_nonneg (a:=v))
  have h := rat_add_le lead (Rat.le_trans price cap)
  unfold room
  change _≤(1-κ/20)*(v:Rat)+κ/20*(v:Rat) at h
  rwa [←Rat.add_mul,show 1-κ/20+κ/20=1 by grind,Rat.one_mul] at h

end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

/-- Share the physical single-position estimate with the slot consumer. -/
theorem settled_slot_shared {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ err : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)
    {A₀ J₀ : Nat}
    (param : BulkBoard.EdgePrecision w v K A₀ J₀ α C.jointFloor μ C.ε δ e ε err)
    (gap : C.ε≤C.κ)
    (i : Fin g) (y : Fin v) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    H.room err i y≤(v:Rat) :=
  (provisionalPressureBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win).room_of_edge_precision cost param gap i y
    (settled_slot_headroom T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win i y)

end BHPT.AtomPrep.AtomDecomposition.Expansion
