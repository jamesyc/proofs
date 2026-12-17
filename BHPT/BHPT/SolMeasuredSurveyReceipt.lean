module
public import BHPT.SolSettledMarkedWatch
public import BHPT.SolOrdinaryDirectionPrice

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n) (P : BulkBoard R v c)

theorem measured_survey_from_print
    {w : Nat} {L : Fin g→Nat} {η e printedDebt bill : Rat}
    (S : Survey D v)
    (book : P.before=J.seat) (early : P.Earlier) (cost : D.Costed w v L)
    (I : D.Installed v) (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    (picked : Box (J.route.matched R I W S.q-P.scorePrice (S.actual P J.route)) (η*(v:Rat)))
    (bank : ∀ z∈S.axis.sites,(S.notice P J.route z).Banked e)
    (seen : Box (S.forecast P J.route-S.paper P J.route) (((v:Rat)*(v:Rat))*printedDebt))
    (pay : S.invoice P J.route e≤bill*((v:Rat)*(v:Rat))) :
    Box (J.route.matched R I W S.q-J.atomGoal S.f) ((η+printedDebt+bill)*(v:Rat)) := by
  have within (i : Fin g) : (F i).order≤v :=
    Nat.le_trans (J.size i) (by have h := J.order; omega)
  have room : S.invoice P J.route e+(v:Rat)*(v:Rat)*printedDebt≤
      (printedDebt+bill)*(v:Rat)*(v:Rat) := by grind
  have price := S.terminal_price (J:=J) P book early cost within bank seen room
  exact TipBook.debit picked price (by grind)

end BHPT.AtomPrep.AtomDecomposition.TipBook
