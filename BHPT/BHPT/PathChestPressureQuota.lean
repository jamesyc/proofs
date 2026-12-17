module
public import BHPT.PathChestPressureEvaluate

@[expose] public section

/-! Quota observers on the same E draw as pointwise pressure. Evaluate
the two diagonal means and every original flip-bucket mean. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame

theorem diag_bit_mean {fm fp : Rat} (hm : 123/100≤fm ∧ fm≤127/100)
    (hp : 123/100≤fp ∧ fp≤127/100) (a z s : Bool) :
    bitMean (CenterLaw.ofDemand fm fp hm hp) a z (fun W => (W.diag s:Rat)) =
       (if s then fp else fm) + ((pointBit a s:Int):Rat)/2 + ((pointBit z s:Int):Rat)/2 := by
  rw [←exact_mean fm fp a z s,bit_mean_rows]
  simp only [diagExpected,conditional,CenterLaw.ofDemand,intCast_sum,row16]
  grind only

theorem bucket_bit_mean (L : CenterLaw) (a z p q r : Bool) :
    bitMean L a z (fun W => indicator (decide (SwitchTape.triple W=(p,q,r)))) = L.pair q r / 2 := by
  have cells (u w : Bool) :
      row16 a z u w (fun W => indicator (decide (SwitchTape.triple W=(p,q,r)))) =
      if u=q ∧ w=r then 8 else 0 := by
    have t : ∀ (u w p q r : Bool),
        row16 false false u w (fun W => indicator (decide (SwitchTape.triple W=(p,q,r)))) =
        if u=q ∧ w=r then 8 else 0 := by decide +kernel
    exact t u w p q r
  rw [bit_mean_rows,cells,cells,cells,cells]
  cases q <;> cases r <;> simp [CenterLaw.pair] <;> grind only

theorem diag_sensor_max (t : Nat) (s : Bool) (x : Rat) (hx : 0≤x) (a : Fin t) (W : SevenWord) :
    (diagonalObserver t x hx s).value a W≤10 := by
  have h : W.diag s ≤ 10 := by
    unfold SevenWord.diag diagonal
    split <;> omega
  exact Rat.intCast_le_intCast.mpr h

theorem bucket_sensor_max (t : Nat) (k : Bool×Bool×Bool) (x : Rat) (hx : 0≤x)
    (a : Fin t) (W : SevenWord) : (bucketObserver t x hx k).value a W≤10 := by
  change indicator _ ≤ 10
  unfold indicator; split <;> decide

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {fm fp : Rat} (hm : 123/100≤fm ∧ fm≤127/100) (hp : 123/100≤fp ∧ fp≤127/100)

def anchorMass (s : Bool) := ((List.finRange t).map fun a =>
  ((pointBit (oldSides E a) s:Int):Rat)/2 + ((pointBit (lastSides E a) s:Int):Rat)/2).sum

def expectedQuota (fm fp : Rat) (s : Bool) : Rat :=
  (t:Rat) * (if s then fp else fm) + anchorMass E s

theorem diag_predicted (s : Bool) (x : Rat) (hx : 0≤x) :
    (diagonalObserver t x hx s).predicted (oldSides E) (lastSides E) (CenterLaw.ofDemand fm fp hm hp) =
      x * expectedQuota E fm fp s := by
  change x * ((List.finRange t).map fun a => bitMean (CenterLaw.ofDemand fm fp hm hp)
      (oldSides E a) (lastSides E a) (fun W => (W.diag s:Rat))).sum = _
  simp only [diag_bit_mean,rat_sum_map_add,rat_sum_const,List.length_finRange,expectedQuota,anchorMass]
  grind only

theorem bucket_predicted (p q r : Bool) (x : Rat) (hx : 0≤x) (L : CenterLaw) :
    (bucketObserver t x hx (p,q,r)).predicted (oldSides E) (lastSides E) L =
      x * ((t:Rat)*(L.pair q r / 2)) := by
  change x * ((List.finRange t).map fun a => bitMean L (oldSides E a) (lastSides E a)
    (fun W => indicator (decide (SwitchTape.triple W=(p,q,r))))).sum = _
  simp only [bucket_bit_mean,rat_sum_const,List.length_finRange]

end BHPT.PathCase.StageG
