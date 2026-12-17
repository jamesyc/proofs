module
public import BHPT.PathDMeasuredMargins

@[expose] public section

/-! A uniform conversion of the D physical rate interval into all
E short-pool and endpoint-count margins. The power tests are only
of order zero, one, or two and need the same total error bill. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

theorem two_power_near {x y e : Rat} (xu : 0≤x ∧ x≤1) (yu : 0≤y ∧ y≤1)
    (h : Near x y e) (e0 : 0≤e) (k : Nat) (k2 : k≤2) : Near (x^k) (y^k) (2*e) := by
  have c : k=0∨k=1∨k=2 := by omega
  rcases c with rfl|rfl|rfl
  · simp only [Rat.pow_zero]
    exact (Near.refl _).grow (Rat.mul_nonneg (by decide) e0)
  · simp only [Rat.pow_one]
    exact h.grow (by grind only)
  · have X := h.scale xu.1
    have Y := h.scale yu.1
    have p := Rat.mul_le_mul_of_nonneg_right xu.2 e0
    have q := Rat.mul_le_mul_of_nonneg_right yu.2 e0
    rw [Rat.one_mul] at p q
    have s : x*y≤y*x := by rw [Rat.mul_comm]; exact Rat.le_refl
    obtain ⟨a,b⟩ := X
    obtain ⟨c,d⟩ := Y
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact ⟨by grind only,by grind only⟩

theorem e_pool_transport {c d ρ p w a e : Rat} (cu : 0≤c ∧ c≤1)
    (ρu : 0≤ρ ∧ ρ≤1) (pu : 0≤p ∧ p≤1) (w0 : 0≤w)
    (a0 : 0≤a) (e0 : 0≤e) (ref : Near p ρ e) (density : d=ρ*c)
    (i : Nat) (i2 : i≤2) :
    w*d^i-(2*w*e+a)≤(w*c^i-a)*p^i ∧
      (w*c^i+a)*p^i≤w*d^i+(2*w*e+a) := by
  have cI := CPanel.unit_pow cu i
  have rI := CPanel.unit_pow ρu i
  have pI := CPanel.unit_pow pu i
  have moved := (two_power_near pu ρu ref e0 i i2).scale (Rat.mul_nonneg w0 cI.1)
  have cost := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left cI.2 w0)
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) e0)
  rw [Rat.mul_one] at cost
  have limit := Rat.mul_le_mul_of_nonneg_left pI.2 a0
  rw [Rat.mul_one] at limit
  have ep (k : Nat) : (ρ*c)^k=ρ^k*c^k := by
    induction k with
    | zero => simp
    | succ i ih => simp only [Rat.pow_succ,ih]; grind only
  rw [density,ep i]
  obtain ⟨hi,lo⟩ := moved
  constructor <;> grind only

theorem e_rate_margins_finite {v : Nat} {c d ρ w a α β Δ e poolE : Rat} {q : GuestScale}
    (cu : 0≤c ∧ c≤1) (ρu : 0≤ρ ∧ ρ≤1) (au : 0≤α ∧ α≤1) (bu : 0≤β ∧ β≤1)
    (d0 : 0<d) (d1 : d≤1) (w0 : 0<w) (a0 : 0≤a) (e0 : 0≤e)
    (lo : Near α ρ e) (hi : Near β ρ e) (density : d=ρ*c)
    (t0 : 0≤poolE) (t1 : poolE<1)
    (fee : 2*w*e+a+8+Δ*(v:Rat)≤poolE*(w*d^2))
    (hits : 2*e*q.cost+a+Δ*(v:Rat)≤q.hitErr) :
    RateMargins v c d w (1-poolE) (1+poolE) a α β Δ q := by
  have wN := Rat.le_of_lt w0
  have core (i : Nat) (i2 : i≤2) : d^2≤d^i := by
    have a := Rat.mul_le_mul_of_nonneg_right d1 (Rat.le_of_lt d0)
    rw [Rat.one_mul] at a
    have t : i=0∨i=1∨i=2 := by omega
    rcases t with rfl|rfl|rfl
    · simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using Rat.le_trans a d1
    · simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using a
    · exact Rat.le_refl
  refine ⟨w0,d0,by grind only,by grind only,?_,?_⟩
  · intro i i2
    have a := (e_pool_transport cu ρu au wN a0 e0 lo density i i2).1
    have b := (e_pool_transport cu ρu bu wN a0 e0 hi density i i2).2
    have t := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (core i i2) wN) t0
    have k := Rat.le_trans fee t
    constructor <;> grind only
  · intro n hn
    have n0 := Rat.natCast_nonneg (a:=n)
    have nc := hn.up
    have ca : (n:Rat)≤q.cost := nc
    have vol := Rat.mul_le_mul_of_nonneg_right cu.2 n0
    have z := Rat.mul_nonneg cu.1 n0
    rw [Rat.one_mul] at vol
    have x := lo.scale (Rat.mul_nonneg (by decide : (0:Rat)≤2) z)
    have y := hi.scale (Rat.mul_nonneg (by decide : (0:Rat)≤2) z)
    have ea := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans vol ca)
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) e0)
    have aA := Rat.mul_le_mul_of_nonneg_left au.2 a0
    have aB := Rat.mul_le_mul_of_nonneg_left bu.2 a0
    rw [Rat.mul_one] at aA aB
    rw [density]
    have L := x.down
    have H := y.up
    constructor <;> grind only

end BHPT.PathCase.StageG
