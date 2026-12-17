module
public import BHPT.PathCaseP3Queries
public import BHPT.PathCaseP2P3Readout

@[expose] public section

/-! The late P3 score is literally the posted normal-slot price
times the original nominal marked mass. This identifies the P3
paint read with the coefficient in the P2 matching ledger. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
    BHPT.TerminalMoments
variable {v g c : Nat}

theorem P3Read.one_normal_price {ι : Type} (L : List ι) (site : ι→Fin g×Fin v)
    (P : BulkPaint v g c) (ink : Fin c) (beta : ι→Rat)
    (key : ι→Name v g)
    (inj : ∀ a b : Fin L.length,key (L.get a)=key (L.get b)→a=b)
    (inc : ∀ a,key a=.inr (site a).1 ∨ key a=.inl (site a).2)
    (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ a∈L,Box (beta a/P.density (guestSlotPort (site a).1 (site a).2,ink)) cap)
    (marks : ι→List (RawAddress v g×Bool))
    (d : Nat) (ω : Address v g→Bool) (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool)
    (σ : BulkTape v g c) :
    let color (a : ι) := BulkWire.color (guestSlotPort (site a).1 (site a).2) ink
    let touch (a : ι) : key a=(color a).pair.1 ∨ key a=(color a).pair.2 := by
      unfold color BulkWire.pair BulkWire.atPort
      rw [guest_slot_literal]
      exact inc a
    let X := P3Read.one L key inj color touch
      (fun a=>beta a/P.density (guestSlotPort (site a).1 (site a).2,ink)) cap cap0 bound marks
    scoreOf (X.late P d ω w) σ =
      (L.map fun a => indicator (takes (marks a) (raw ω))*
        slotFactor P (fun z=>P.bank.portState P.rounds d (realKeep ω) z w) σ ink (site a).1 (site a).2*beta a).sum := by
  dsimp only
  rw [P3Read.late_score]
  unfold p3Signal P3Read.one
  let f a := indicator (takes (marks a) (raw ω))*
        slotFactor P (fun z=>P.bank.portState P.rounds d (realKeep ω) z w) σ ink (site a).1 (site a).2*beta a
  have mapL : (List.finRange L.length).map (fun i=>L.get i)=L := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have e := congrArg (fun J=>(J.map f).sum) mapL
  rw [List.map_map] at e
  rw [←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let u := L.get a
  let fcolor := BulkSlice.BulkPaintRead (fun z=>P.bank.portState P.rounds d (realKeep ω) z w) σ P
    (guestSlotPort (site u).1 (site u).2,ink)
  let density := P.density (guestSlotPort (site u).1 (site u).2,ink)
  change (if takes (marks u) (raw ω) then (beta u/density)*fcolor else 0)=
    indicator (takes (marks u) (raw ω))*(fcolor/density)*beta u
  cases b : takes (marks u) (raw ω)
  · simp [indicator,Rat.zero_mul]
  · simp only [indicator,ite_true,Rat.one_mul,Rat.div_def]
    grind

end BHPT.PathCase.RawThin
