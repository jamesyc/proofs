module
public import BHPT.PathChestBridgeVariance

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

theorem Tally.pos (T : Tally p w r k u n) : 0 < u := by
  have hp : (0:Rat) < k := Rat.natCast_pos.mpr T.kpos
  have z := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (show (0:Rat) < 200 by decide) hp) hp) hp
  exact Rat.natCast_pos.mp (by have := T.coarse;grind)

theorem Tally.big (T : Tally p w r k u n) : 0 < n := by
  have z := Rat.mul_pos (Rat.mul_pos (show (0:Rat) < 8000 by decide)
    (Rat.natCast_pos.mpr T.kpos)) (Rat.natCast_pos.mpr T.pos)
  exact Rat.natCast_pos.mp (by have := T.floor;grind)

theorem Tally.variance (T : Tally p w r k u n) :
    100*(n*n)*(joint p w r*(1000*u)+3*n)+100*(low p w r*low p w r)*(1000*u)*n ≤
    200*low p w r*n*(1000*u)*low p w r + low p w r*low p w r*(1000*u)*(1000*u) := by
  have h := (density_rounding (x:=(n:Rat)) (z:=(low p w r:Rat)) T.order T.error T.density
    Rat.natCast_nonneg T.near Rat.natCast_nonneg (ceil_above _)).2
  have f := Rat.natCast_le_natCast.mpr T.low_bound
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at f
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  exact pay_variance _ _ _ _ _ _ Rat.natCast_nonneg Rat.natCast_nonneg
    Rat.natCast_nonneg Rat.natCast_nonneg T.error f T.upper h T.tolerance T.coarse

def Tally.scale (T : Tally p w r k u n) : Rect.Scale u n n where
  P := low p w r
  Q := n
  low := low p w r
  joint := joint p w r
  u_pos := T.pos
  P_pos := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) T.pos) T.low_bound
  Q_pos := T.big
  minimum := Nat.mul_le_mul_right _ (by have := T.low_bound; omega)
  variance := T.variance

theorem Stats.room (q : Stats M L K p w r) (h : Tally p w r k u L.length) :
    Rect.Conditions M L K u := by
  have row : ∀ x ∈ L, low p w r ≤ K.countP (M x) := by
    intro x hx
    apply ceil_max
    have := (q.one _ hx).down
    grind
  have col : ∀ y ∈ K, low p w r ≤ L.countP (fun x => M x y) := by
    intro y hy
    apply ceil_max
    have := (q.other _ hy).down
    grind
  refine ⟨fun x hx => Nat.le_trans h.low_bound (row x hx),
    fun y hy => Nat.le_trans h.low_bound (col y hy),?_⟩
  intro X Y hn kn a b' size size'
  rw [q.square]
  have h' : Tally p w r k u K.length := q.square ▸ h
  refine Rect.mixing h'.scale size size' q.cols kn b' (fun x hx => row x (a hx)) ?_
  intro x hx
  apply Rect.few_exceptions (fun y => y == x)
  · rw [←List.count_eq_countP,hn.count_of_mem hx]
    decide
  intro y hy neq
  have g : x ≠ y := by intro eq; simp [eq] at neq
  exact Rat.natCast_le_natCast.mp (Rat.le_trans (q.pair _ (a hx) _ (a hy) g) (ceil_above _))

end BHPT.PathCase.Engine.Clear
