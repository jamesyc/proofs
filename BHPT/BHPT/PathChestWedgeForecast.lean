module
public import BHPT.PathChestAnnularWedges

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

def target (p : Rat) (δ : Role → Rat) (g : Option (Fin j)) (c : Role) :=
  p*(chance δ g c.next * chance δ g c.prev)

theorem stem_limit (hp : 0 ≤ p ∧ p ≤ 1)
    (bounds : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) (g : Option (Fin j)) (c : Role) (b : Nat) :
    0 ≤ p*p*(chance δ g c.prev*b) ∧ p*p*(chance δ g c.prev*b) ≤ b := by
  have s := chances bounds g c.prev
  have a := Rat.mul_nonneg hp.1 hp.1
  have h := Rat.natCast_nonneg (a:=b)
  have q := Rat.mul_nonneg s.1 h
  refine ⟨Rat.mul_nonneg a q,?_⟩
  have u := multiply hp.2 hp.2 hp.1 (show (0:Rat) ≤ 1 by decide)
  have v := rt s.2 h
  have w := rt u q
  grind only

theorem wedge_row (val : Valid E) (reg : Regular E (List.finRange b) (List.finRange b) p h)
    (mixed : GuestOrder E C p δ h) (fee : 0 ≤ h)
    (g : Option (Fin j)) (c : Role) (x y : Fin b) :
    Small (h*b)
      (total (List.finRange b) (fun z => indicator (cells E C g c x y z)) -
        indicator (stem E C g c x y)*(p*p*(chance δ g c.prev*b))) := by
  by_cases hit : stem E C g c x y
  · simpa only [cells_eq,hit,Bool.true_and,indicator,ite_true,Rat.one_mul] using
      cap_count reg mixed g c (unequal val hit)
  have left : total (List.finRange b) (fun z => indicator (cells E C g c x y z)) = 0 := by
    apply total_zero
    intro z _
    simp [cells_eq,hit,indicator]
  rw [left]
  have u : indicator (stem E C g c x y) = 0 := by simp [indicator,hit]
  rw [u,Rat.zero_mul,sub_nil]
  exact Small.zero (Rat.mul_nonneg fee Rat.natCast_nonneg)

theorem wedge_forecast (val : Valid E)
    (reg : Regular E (List.finRange b) (List.finRange b) p h)
    (mixed : GuestOrder E C p δ h) (fee : 0 ≤ h)
    (hp : 0 ≤ p ∧ p ≤ 1) (bounds : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1)
    (g : Option (Fin j)) (c : Role) (x : Fin b) :
    Small (2*h*b*b) (wedgeCount E C g c x - p*p*b*(target p δ g c*b)) := by
  have k := total_small (L:=List.finRange b)
    (fun y _ => wedge_row val reg mixed fee g c x y)
  rw [mass_all,sub_total,total_mul] at k
  have y := stem_limit hp bounds g c b
  have q := k.add ((stem_count reg mixed g c x).weigh y.1 y.2)
  have o := q.lo
  have i := q.hi
  unfold wedgeCount target
  exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.Engine.Measure
