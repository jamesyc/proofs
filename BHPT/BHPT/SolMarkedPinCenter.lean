module
public import BHPT.TerminalMarkedPinDrift

@[expose] public section

/-! Exact center for the first terminal witness on the original pin
roster. Idle ranks at a hub contribute zero before any draw. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)

theorem pin_mark_goal (p : Rat) (y : Fin v) :
    J.pinGoal (jMean D p y) =
      (A.hub.attach.map fun h =>
        (Series (J.pinMarkWeight (fun _=>false) y h):Rat)*
          (p*J.book.pin.O h.val.site y/(v:Rat))).sum := by
  unfold pinGoal
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [Orientation.series_map, PinColor.cast_sum_nat,List.map_map,Rat.mul_comm _ (p*J.book.pin.O h.val.site y/(v:Rat)),←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold testMean Routing.pinPart Routing.weight Routing.sent pinMarkWeight
  by_cases haveOwner : ∃ u,J.route.owner u=.inl ⟨h,j⟩
  · simp only [haveOwner,dite_eq_left]
    change ((List.finRange v).map (fun z =>
      J.book.pin.O h.val.site z*(if z=y then p*1 else 0)/(v:Rat))).sum=_
    have eq : (fun z => J.book.pin.O h.val.site z*(if z=y then p*1 else 0)/(v:Rat))=
        (fun z => if z=y then p*J.book.pin.O h.val.site z/(v:Rat) else 0) := by
      funext z
      by_cases h : z=y <;> simp [h,Rat.mul_comm,Rat.div_def]
    rw [eq,Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange y)]
    simp [haveOwner,Rat.mul_one]
  · simp [haveOwner,Rat.div_def,rat_sum_const]

end BHPT.AtomPrep.AtomDecomposition.TipBook
