module
public import BHPT.AtomDecompBBsurvey

@[expose] public section

/-! Restrict rectangular sums to their true single row or column.
The active test at the protected corner is not charged twice. -/
namespace BHPT.AtomPrep.PinMerge.Stripe
open Binary Coins Nibble AtomDecomposition
variable {v g : Nat}

theorem total (L : Stripe v g) (f : Fin g→Fin v→Rat)
    (out : ∀ i y,(i,y)∉L.sites → f i y=0) :
    ((List.finRange g).map fun i => ((List.finRange v).map (f i)).sum).sum=
      (L.sites.map fun z => f z.1 z.2).sum := by
  cases L with
  | row j =>
    have eq (i : Fin g) :
        ((List.finRange v).map (f i)).sum=
          if i=j then ((List.finRange v).map (f i)).sum else 0 := by
      split
      · rfl
      next ne =>
        have h : f i=fun _=>0 := funext (fun y => out i y
          (fun m => ne ((at_row j _).mp m)))
        rw [h,rat_sum_const,Rat.mul_zero]
    rw [List.map_congr_left (fun i _ => eq i),Lens.one_site _ (List.nodup_finRange _)
      (List.mem_finRange j) (fun i => ((List.finRange v).map (f i)).sum)]
    rw [sites,List.map_map]
    rfl
  | column z =>
    rw [sites,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    refine Eq.trans ?_ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange z) (f i))
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    split
    · rfl
    next ne => exact out i y (fun m => ne ((at_column z _).mp m))

theorem length (L : Stripe v g) (h : g≤2*v) :
    L.sites.length≤2*v := by
  cases L <;> simp only [sites,List.length_map,List.length_finRange] <;> omega

end BHPT.AtomPrep.PinMerge.Stripe

namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : TipBook.Tape J B C)
    (P : BulkBoard R v c)
    {a p b e δ η : Rat}


namespace Survey
variable (E : Survey D v) (H : D.Routing A)

theorem live_zero (i : Fin g) (y : Fin v) (out : (i,y)∉E.axis.sites) :
    P.actual i y (E.coeff P H y)=0 := by
  have h (a) (m : a∈D.atGuest i) (x : P.Idx a) : E.coeff P H y a x=0 :=
    (E.off P H a x y (by rw [P.here m];exact out)).1
  unfold BulkBoard.actual BulkBoard.total
  apply Eq.trans _ (show ((D.atGuest i).map (fun _ => (0:Rat))).sum=0 by
    rw [rat_sum_const,Rat.mul_zero])
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  simp only [h a m,Rat.zero_mul,rat_sum_const,Rat.mul_zero]

theorem goal_zero (i : Fin g) (y : Fin v) (out : (i,y)∉E.axis.sites) :
    P.ideal i y (fun a x => E.mean P H a x y)=0 := by
  have h (a) (m : a∈D.atGuest i) (x : P.Idx a) : E.mean P H a x y=0 :=
    (E.off P H a x y (by rw [P.here m];exact out)).2
  unfold BulkBoard.ideal BulkBoard.total
  apply Eq.trans _ (show ((D.atGuest i).map (fun _ => (0:Rat))).sum=0 by
    rw [rat_sum_const,Rat.mul_zero])
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  simp only [h a m,Rat.zero_mul,rat_sum_const,Rat.mul_zero]

theorem receipt :
    P.scorePrice (E.actual P H)=
      (E.axis.sites.map fun z => P.actual z.1 z.2 (E.coeff P H z.2)).sum :=
  E.axis.total (fun i y => P.actual i y (E.coeff P H y)) (E.live_zero P H)

end Survey
end BHPT.AtomPrep.AtomDecomposition
