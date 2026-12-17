module
public import BHPT.AtomDecompAWbook

@[expose] public section

/-! The S colors are debited by exactly the rates of the generated
roster. The unit cost of every terminal is normalized by the original
host order, not by the number of eligible labels. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble TerminalMoments PinMerge PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n}

structure Tape (J : TipBook R A n) (B : NativeBank v g) (C : SColorScale) where
  old : List (Edge v)
  sk : Fin g→List (Fin v)
  radius : Nat
  all : B.lines=(rosterPins A.hub
    (actualPinMask A.hub old sk J.book.pin.exceptional radius)).map RosterPin.line
  mass : ∀ a∈rosterPins A.hub (actualPinMask A.hub old sk J.book.pin.exceptional radius),
    B.mass a.line=rosterBase J.book.pin.O a.hub a.tip
  stock : C.stock=(rosterLoadProfile A.hub n J.v0).stock
  rem : C.δ≤J.b
  pay : 2≤(J.κ-C.κ)*(v:Rat)
  amount : (D.idList.length:Rat)=C.leaf*(n:Rat)*(v:Rat)

namespace Tape
variable (T : Tape J B C)

noncomputable def colors : SColorTargets B C :=
  A.from_seats J.order J.v0 J.n0 J.b0 J.book T.old T.sk T.radius B T.all T.mass
    C T.rem J.margin J.b1 J.k0 J.sound J.same J.size T.pay J.seat J.bounded
    J.plan.target J.tight J.plan.target_nonneg

theorem mass_exact : T.colors.terminal=J.plan.target := rfl
theorem stock_exact : T.colors.remainder=J.book.residual := rfl
theorem seat_exact : T.colors.ordinary=J.seat.demand := rfl

theorem seat_paid {c : Nat} (P : BulkBoard R v c) (matchSeat : P.before=J.seat) (i y) :
    T.colors.ordinary i y=P.ideal i y (fun _ _ => 1)*(v:Rat)⁻¹ := by
  rw [T.seat_exact,←matchSeat,P.before_exact]

theorem balanced : J.plan.UniformFlux T.colors :=
  J.plan.spine T.colors J.book J.v0 J.b0 J.b1 J.m1 J.source J.turn J.openSource
    (fun _ => rfl) T.stock_exact T.stock

include T in
theorem nonempty : 0<D.idList.length := by
  apply Rat.natCast_pos.mp
  rw [T.amount]
  have h : 0<C.leaf := by have := C.term0; have := C.ε0; grind
  exact Rat.mul_pos (Rat.mul_pos h (Rat.natCast_pos.mpr J.n0)) (Rat.natCast_pos.mpr J.v0)

end Tape
end BHPT.AtomPrep.AtomDecomposition.TipBook
