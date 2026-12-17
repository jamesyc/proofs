module
public import BHPT.PathCaseP3PaintReads
public import BHPT.PathCaseRawThinHook
public import BHPT.AtomBulkFinishVote

@[expose] public section

/-! The P3 scores fit the joined A1/A2 sampling receipt using their
actual marked width envelope. The independent thinning extensions
are never regenerated for the later merge and paint stages. -/
namespace BHPT.PathCase.RawThin.P3Read
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g c : Nat} (X : P3Read v g c) (P : BulkPaint v g c)

theorem early_budget (k Q : Nat) (D T : Rat) (D0 : 0≤D)
    (native : ∀ a,nativeWidth (X.column.early P) a≤D)
    (total : rangeTotal (allNativePorts v g) (X.column.early P)≤T)
    (few : ∀ i,(X.markers i).length≤k)
    (once : ∀ a i j,a∈markAddresses (X.markers i)→a∈markAddresses (X.markers j)→i=j)
    (point : D+X.column.cap≤1/(Q:Rat))
    (energy : (D+X.column.cap)*(T+(X.column.count:Rat)*((2*k:Nat):Rat)*X.column.cap)≤1/(Q:Rat)) :
    VerifiedReadBudget (coordinates v g) (X.early P) Q := by
  let I := List.finRange X.column.count
  let R := X.column.event (BulkWire.early P) (BulkWire.early_unit P)
  have cap0 := X.column.cap0
  have cp (i : Fin X.column.count) (_ : i∈I) : (R i).width≤X.column.cap := Rat.le_refl
  let zero := X.early_box P
  change VerifiedReadBudget (coordinates v g)
    (I.map fun i=>markRead (R i) (X.markers i) (zero i)) Q
  refine ⟨D+X.column.cap,Rat.add_nonneg D0 cap0,?_,point,?_⟩
  · intro a
    exact mark_point_budget I (List.nodup_finRange _) R X.markers zero a X.column.cap D cap0 cp
      (native a) (fun i _ j _=>once a i j)
  · apply Rat.le_trans _ energy
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.add_nonneg D0 cap0)
    have e := mark_total_budget I (coordinates v g) distinct R X.markers zero X.column.cap cap0 cp
      k (fun i _=>few i)
    rw [native_width_total] at e
    change _ ≤ rangeTotal (allNativePorts v g) (X.column.early P) +
      (I.length:Rat)*((2*k:Nat):Rat)*X.column.cap at e
    exact Rat.le_trans e (rat_add_le total
      (by rw [show I.length=X.column.count from List.length_finRange]; exact Rat.le_refl))

theorem paint_transfer (d : Nat) (ω : Address v g→Bool)
    (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool) (σ : BulkTape v g c)
    (q ρ : Rat) (p : Fin g→Rat) (s lo e δ : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (outer : GoodRead (coordinates v g) (probability q ρ p) δ ω (X.early P))
    (middle : GoodRead (planAddresses (bulkPlanSize P (realKeep ω)) P.rounds)
       (planProb s) δ w (X.middle P d ω))
    (late : GoodRead (colorTapeAddresses P.stock (allNativePorts v g))
       (colorTapeProb P.stock) δ σ (X.late P d ω w)) :
    Box (scoreOf (X.late P d ω w) σ-
      expectation (probability q ρ p) (coordinates v g) (scoreOf (X.early P)))
      (3*δ+e*((List.finRange X.column.count).map fun i=>
        if paidMarks X.markers ω i then (X.column.coeff i).abs else 0).sum) := by
  have a := outer
  have b := middle
  have z := late
  unfold GoodRead at a b z
  rw [show scoreOf (X.late P d ω w)=_ from funext (X.late_score P d ω w),
    p3_late_mean,←X.middle_score P d ω w] at z
  rw [←X.late_score P d ω w σ] at z
  have c := p3_middle_bias (List.finRange X.column.count) X.wire X.markers X.column.coeff
    P d ω s lo e s0 s1 lo0 low e0 gain
  dsimp only at c
  rw [←funext (X.middle_score P d ω),←X.early_score P ω] at c
  have box := z.add (b.add (c.add a))
  exact ⟨by have h := box.1; grind,by have h := box.2; grind⟩

end BHPT.PathCase.RawThin.P3Read
