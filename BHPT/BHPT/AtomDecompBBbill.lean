module
public import BHPT.AtomDecompBBprice

@[expose] public section

/-! Turn the real signed ordinary census over a single stripe into
the terminal-parent receipt. The exceptional and omitted charges
are accounted for in the same units as the public correlation
test, before dividing out one factor of the host order. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : TipBook.Tape J B C)
    (P : BulkBoard R v c)
    {a p b e δ η : Rat}


namespace Survey
variable (E : Survey D v) (H : D.Routing A)

noncomputable def live (y : Fin v) (i : Fin g) :=
  P.slotPrice i y*P.ideal i y (E.coeff P H y)

noncomputable def forecast :=
  (E.axis.sites.map fun z => E.live P H z.2 z.1).sum

noncomputable def paper :=
  (E.axis.sites.map fun z => P.ideal z.1 z.2 (fun a x => E.mean P H a x z.2)).sum

noncomputable def notice (z : Fin g×Fin v) :=
  P.census z.1 z.2 (E.coeff P H z.2) (E.adequate P H z.2)

noncomputable def account (e : Rat) (z : Fin g×Fin v) :=
  P.debit (E.notice P H z) e+(E.notice P H z).ticket*(P.lost z.1 z.2:Rat)

noncomputable def invoice (e : Rat) :=
  (E.axis.sites.map (E.account P H e)).sum

theorem at_cost {w : Nat} {L : Fin g→Nat}
    (early : P.Earlier) (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v)
    (bank : ∀ z∈E.axis.sites,(E.notice P H z).Banked e) :
    Box ((v:Rat)*P.scorePrice (E.actual P H)-E.forecast P H) (E.invoice P H e) := by
  rw [E.receipt,forecast,←rat_sum_map_scale,←rat_sum_map_sub,invoice]
  exact sum_box _ _ _ (fun z m => (P.slot_bill early cost (within z.1) z.2
    (E.coeff P H z.2) (E.adequate P H z.2) (bank z m)).both)

theorem terminal_price {w : Nat} {L : Fin g→Nat}
    (book : P.before=J.seat)
    (early : P.Earlier) (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v)
    (bank : ∀ z∈E.axis.sites,(E.notice P J.route z).Banked e)
    (printed : Box (E.forecast P J.route-E.paper P J.route) b)
    (room : E.invoice P J.route e+b≤δ*(v:Rat)*(v:Rat)) :
    Box (P.scorePrice (E.actual P J.route)-J.atomGoal E.f) (δ*(v:Rat)) := by
  have s := TipBook.debit (E.at_cost P J.route early cost within bank) printed room
  rw [paper,←E.center P book] at s
  have v0 := Rat.natCast_pos.mpr J.v0
  constructor
  · apply Rat.le_of_mul_le_mul_right _ v0
    exact Rat.le_trans (by grind) (Rat.le_trans s.1 (by grind))
  · apply Rat.le_of_mul_le_mul_right _ v0
    exact Rat.le_trans (by grind) s.2

variable {P}
theorem covered {Z : List (Fin v)} {r : Nat} {w : Nat} {L : Fin g→Nat}
    {k : NativePort v g→Bool} {tests : List (BulkWatch P.job)}
    (h : Recorded P) (Q : P.Built P.noChanges k tests η)
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (book : P.before=J.seat)
    (early : P.Earlier) (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v)
    (mem : E.watch P J.route∈tests)
    (bank : ∀ z∈E.axis.sites,(E.notice P J.route z).Banked e)
    (printed : Box (E.forecast P J.route-E.paper P J.route) b)
    (room : E.invoice P J.route e+b≤δ*(v:Rat)*(v:Rat))
    (pins : Box (J.route.pinned O E.q-J.pinGoal E.f) ((η+δ)*(v:Rat))) :
    J.TwoReads h.installed O Q.paid E.q E.f (η+δ) := by
  refine ⟨pins,?_⟩
  have act := Q.score_close (E.actual P J.route) E.axis (E.active P J.route) mem
  exact TipBook.debit act (E.terminal_price P book early cost within bank printed room)
    (by rw [Rat.add_mul];exact Rat.le_refl)

end Survey
end BHPT.AtomPrep.AtomDecomposition
