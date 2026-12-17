module
public import BHPT.PathChestFirstPrices

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

variable {u₀ : Nat} {s : Cascade.Scale} {V : List (Fin b)} {Z : ArcStock b}

theorem exposure (q : Vortex E s.a s.m s.T p (List.finRange b) I O V Z R)
    (r : Plain s p) :
    Exposure (s.view R I O p) s.a (levelFee s.k s.t) := by
  have raw := first_mass s q
  have eq := raw.1
  have z := raw.2
  have base := casts r.base6
  have a := rt base (mass0 I)
  have i := mass0 I
  have m := mass_pos (Nat.lt_of_lt_of_le r.positive_m q.first.ample)
  have pay := budget r
  exact ⟨base,show 0 < mass O by grind only,(price_order r).2.2,r.density.2,eq,
    show (s.a:Rat)*mass I ≤ 4*mass O by grind only,pay.2.1,pay.2.2.1,
    Rat.le_of_lt r.rpos⟩

theorem window_cost (q : Vortex E s.a s.m s.T p (List.finRange b) I O V Z R)
    (large : engineCut s.a s.m s.T u₀ ≤ b) (r : Plain s p) (tp : 0 < s.T) :
    (s.a:Rat)*mass (I++labels Z) ≤ 4*b := by
  have a := r.base6
  have g := first_cost (k:=u₀) (by omega) (by rw [List.length_finRange];exact large)
    q.first q.rest
  have c := Nat.mul_le_mul_left 2 q.openGraph.placed.cost
  have cap := Nat.le_trans (Nat.le_mul_of_pos_right _ tp) g.1
  have len : (labels Z).length ≤ I.length := by rw [label_count];omega
  have n := lt_scale (Rat.natCast_le_natCast.mpr len) (Rat.natCast_nonneg (a:=s.a))
  have d := (first_mass s q).2
  rw [Clear.rat_append]
  unfold mass at *
  grind only

def CalibratedMarks (C : Chest b j) (p : Rat) (δ : Role → Rat) (a u : Rat)
    (L : List (Triangle b)) :=
  ∀ (g : Option (Fin j)) (c : Role) (x : Fin b), Small (50*u*b)
    (a*((marked C g c x (L.map Cascade.triple):Rat)-target p δ g c*b))

theorem full_marks (r : Plain s p) (tp : 0 < s.T)
    (frame : C.Frame A) (completed : C.Cycles A (L++K))
    (reg : Regular (full C A) (List.finRange b) (List.finRange b) p (s.T:Rat)⁻¹)
    (mixed : GuestOrder (full C A) C p δ (s.T:Rat)⁻¹)
    (unit : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1)
    (q : Vortex (full C A) s.a s.m s.T p (List.finRange b) I O V Z R)
    (large : engineCut s.a s.m s.T u₀ ≤ b)
    (bills : Receipt s (s.view R I O p) (L.map Cascade.triple) (menu C O)) :
    CalibratedMarks C p δ s.a ((s.k:Rat)*s.k) (L++K) := by
  have bd := budget r
  have a0 := Rat.natCast_nonneg (a:=s.a)
  have u1 := Rat.natCast_le_natCast.mpr (show 1 ≤ s.k*s.k from
    Nat.mul_pos r.toTariff.positive r.toTariff.positive)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u1
  intro g c x
  apply receipt_all (O:=O) frame completed reg a0 bd.2.2.2 u1 c x
  intro i
  exact receipt_visible (s:=s) (v:=s.view R I O p)
    (exposure q r) (distinct_bills frame completed) q.first.step.part q.openGraph.exact
    (window_cost q large r tp) (valid_full frame) reg mixed
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr tp)))
    bd.2.2.2 unit bd.1 r.toTariff.thick_square
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) bills i c x


end BHPT.PathCase.Engine.Measure
