module
public import BHPT.TerminalTailCatalogue

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep AtomPrep.PinMerge AtomPrep.PinColor
variable {v g c : Nat}

theorem not_terminal_of_protected (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (keep : NativePort v g→Bool) (bits : ∀ a,(st a).protectedBit= !(keep a))
    (u : NativePort v g) (p : keep u=false) : notTerminal P.stock st σ u=false := by
  apply (not_terminal_false ..).mpr
  unfold ColorStock.finiteChoice
  rw [bits,p]
  rfl

/-- Switch from the full printed terminal stock to the initially
protected substock, on the same bit tape and with the same old
exception ledger. -/
def ProtectedSurvival.for_initial_keep {F : Family g}
    (L : Leaf.Frames F v) (P : BulkPaint v g c) (st : BulkStatus v g)
    (σ : BulkTape v g c) (a : Fin c) (real : ∀ u,(P.stock u).terminal=a)
    (keep : NativePort v g→Bool) (bits : ∀ u,(st u).protectedBit= !(keep u))
    (H : ProtectedSurvival (notTerminal P.stock st σ) (Leaf.paidResidual L) (Leaf.unpaidSeats L)) :
    ProtectedSurvival keep (Leaf.paidResidual L) (Leaf.reservedSeats L (rawTerminalSlots P st σ a)) where
  old := H.old
  masked := H.masked
  edge e p fresh := H.edge e (not_terminal_of_protected P st σ keep bits _ p) fresh
  slot i y p fresh := Bool.and_eq_true_iff.mpr
    ⟨raw_terminal_slot_survives P st σ a keep bits (fun _ _ => real _) i y p,
      H.slot i y (not_terminal_of_protected P st σ keep bits _ p) fresh⟩

theorem native_ideal_symm {H : List (HubPlacement v g)} {n A : Nat} {δ M : Rat}
    {L : LoadProfile v} (J : RosterJointBook H n A δ M L)
    {B : NativeBank v g} {C : SColorScale} (T : SColorTargets B C)
    (r : T.remainder=J.residual) :
    ∀ x y,T.ideal x y=T.ideal y x := by
  intro x y
  unfold SColorTargets.ideal
  rw [r,J.exact_residual x y,J.exact_residual y x,Rat.add_comm]

namespace FrozenOrigins
variable {m : Nat} (A : FrozenOrigins m v g) (M : Rat)
variable (W : ∀ u y z,Box ((A.coeffs M).weight u y z) 1)
variable {B : NativeBank v g} {C : SColorScale}

/-- An immutable precolored test menu is read only at the actual
parent sites after the frame is paid; no tests are enrolled late. -/
theorem paid_tail_menu (T : SColorTargets B C) (v0 : 0<v) (n : Nat)
    (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (sym : ∀ x y,T.ideal x y=T.ideal y x)
    (home : Fin g→Fin v→Prop) (r : Nat) (δ e : Rat) (e0 : 0≤e)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.bulkPaint n scale protect) keep)→Bool) (σ : BulkTape v g 5)
    {F : Family g} (L : Leaf.Frames F v) (p : TerminalRoster m v g)
    (guest : p.guest=A.guest) (phy : A.physical=fun a=>TailProbe.physicalAim T a.1 a.2)
    (seat : A.mask=TailProbe.seatAim T)
    (far : ∀ u,¬Within (hubIncidence home) (r+r) (.inl (p.image u)) (.inr (p.guest u)))
    (obs : let P := T.bulkPaint n scale protect
      ∀ Y∈A.tailMenu M W v0 home r,Box (scoreOf (Y.late P d keep ω) σ-Y.Estimate P) (3*δ+Y.cost P*e))
    (H : let P := T.bulkPaint n scale protect
      let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d keep a ω
      ProtectedSurvival (notTerminal P.stock st σ) (Leaf.paidResidual L) (Leaf.unpaidSeats L))
    (S D Q : Nat)
    (upper : let P := T.bulkPaint n scale protect
      let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d keep a ω
      ∀ y,(Leaf.paidResidual L).degree y≤(rawTerminalGraph P st σ 1).degree y+S)
    (edge : ∀ y,(oldNeighbors H.old y).length≤D) (slots : ∀ i,(H.masked i).length≤Q) :
    let P := T.bulkPaint n scale protect
    let st : BulkStatus v g := fun a=>P.bank.portState P.rounds d keep a ω
    ∀ u,Box
      (A.observedTest M p (Leaf.paidResidual L) (Leaf.reservedSeats L (rawTerminalSlots P st σ 1)) (.tail u (p.image u))-
        A.idealTest M (.tail u (p.image u)))
      ((3*δ+2*e+(2*C.ε*C.stock⁻¹+(v:Rat)⁻¹))*(v:Rat)+((S+2*D+Q:Nat):Rat)) := by
  intro P st u
  let y := p.image u
  let X := A.tailProbe M W u y
  have far_at : ¬Within (hubIncidence home) (r+r) (.inl y) (.inr (A.guest u)) := by
    rw [←guest]
    exact far u
  have a := obs (X.column v0) (A.tail_menu_mem M W v0 home r u y far_at)
  rw [A.tail_observable M W p guest T phy seat _ _]
  exact X.S_tail T v0 n scale protect rfl sym d keep ω σ L S D Q δ e e0 a H (upper y) edge (slots _)

end FrozenOrigins
end BHPT.TerminalMoments
