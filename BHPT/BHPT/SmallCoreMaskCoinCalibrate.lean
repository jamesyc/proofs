module
public import BHPT.SmallCoreMaskCoinSource
public import Init.Data.Nat.Sqrt.Lemmas

@[expose] public section

/-! Explicit square-root calibrated concentration for every local
mask check. For polynomially many tests, one actual coin outcome
satisfies them all. -/
namespace BHPT.SmallCore.MaskCoins

open SafePairs

def rootNeed (d : Nat) : Nat := max 10 ((4096*d)^2)
def maskCutoff (d : Nat) : Nat := (rootNeed d)^2
def scale (q : Nat) : Rat := (1:Rat)/(128*(Nat.sqrt q:Rat))
def slack (q d : Nat) : Rat := (q:Rat)/(d:Rat)

theorem sqrt_room (q d : Nat) (large : maskCutoff d≤q) :
    rootNeed d≤Nat.sqrt q ∧ Nat.sqrt q*Nat.sqrt q≤q ∧ q≤4*Nat.sqrt q*Nat.sqrt q := by
  let m := Nat.sqrt q
  have low : rootNeed d≤m := by
    by_cases h : rootNeed d≤m
    · exact h
    · have lt := Nat.lt_succ_sqrt q
      have up := Nat.mul_le_mul (show m+1≤rootNeed d by omega) (show m+1≤rootNeed d by omega)
      unfold maskCutoff at large
      rw [Nat.pow_two] at large
      change q<(m+1)*(m+1) at lt
      omega
  have m1 : 1≤m := Nat.le_trans (Nat.le_trans (by decide) (Nat.le_max_left 10 _)) low
  have up := Nat.mul_le_mul (show m+1≤2*m by omega) (show m+1≤2*m by omega)
  have lt := Nat.lt_succ_sqrt q
  change q<(m+1)*(m+1) at lt
  have eq : (2*m)*(2*m)=4*m*m := by
    calc
      _=(2*2)*m*m := by ac_rfl
      _=_ := rfl
  rw [eq] at up
  refine ⟨low,Nat.sqrt_le q,?_⟩
  change q≤4*m*m
  omega

theorem scale_positive {q d : Nat} (large : maskCutoff d≤q) : 0<scale q := by
  have h := (sqrt_room q d large).1
  have root : 0<Nat.sqrt q := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 10 _)) h
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr
    (Rat.mul_pos (by decide : (0:Rat)<128) (Rat.natCast_pos.mpr root)))

theorem slack_nonnegative (q d : Nat) (pos : 0<d) : 0≤slack q d :=
  Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)))

def Check.tail (C : Check b q) (d : Nat) (large : maskCutoff d≤q) (pos : 0<d)
    (negative : Bool) : Coins.TailTest (Addr b q) :=
  ⟨C.observed negative,C.readingWidth,scale q,slack q d,32,
    Rat.le_of_lt (scale_positive large),slack_nonnegative q d pos,by decide⟩

theorem Check.tail_certified (C : Check b q) (d : Nat) (large : maskCutoff d≤q) (pos : 0<d)
    (negative : Bool) : (C.tail d large pos negative).Certified (tape b q) := by
  let m := (Nat.sqrt q:Rat)
  let D := 128*m
  let s := scale q
  have margin := (sqrt_room q d large).1
  have n1 : 1≤Nat.sqrt q := Nat.le_trans (Nat.le_trans (by decide) (Nat.le_max_left 10 _)) margin
  have m1 : (1:Rat)≤m := Rat.natCast_le_natCast.mpr n1
  have Dpos : 0<D := by dsimp only [D]; grind
  have s0 : 0≤s := Rat.le_of_lt (scale_positive large)
  have cancel : s*D=1 := Rat.div_mul_cancel (Rat.ne_of_gt Dpos)
  refine ⟨fun a _ => C.has_width negative a,?_,?_⟩
  · intro a _
    have h := Rat.mul_le_mul_of_nonneg_left (C.width_bound a) s0
    change s*C.readingWidth a≤(1:Rat)/2
    apply Rat.le_trans h
    apply Rat.le_of_mul_le_mul_right _ Dpos
    dsimp only [D] at *
    grind
  · change (List.map (fun a => 2*(s*C.readingWidth a)*(s*C.readingWidth a)) (tape b q)).sum≤_
    rw [C.support_variance s]
    have reads := Rat.natCast_le_natCast.mpr C.readBudget
    have upp := Rat.natCast_le_natCast.mpr (sqrt_room q d large).2.2
    push_cast at reads upp
    change (q:Rat)≤4*m*m at upp
    have eq : (2*(s*2)*(s*2))*(D*D)=8 := by grind
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos Dpos Dpos)
    change _≤(1:Rat)/2*(D*D)
    rw [Rat.mul_assoc,eq]
    have up44 := Rat.mul_le_mul_of_nonneg_left upp (by decide : (0:Rat)≤44)
    change (C.reads.length:Rat)≤44*(q:Rat) at reads
    have bound : (C.reads.length:Rat)≤176*m*m := by
      apply Rat.le_trans reads
      exact Rat.le_trans up44 (by
        have eq' : (44:Rat)*(4*m*m)=176*m*m := by grind
        rw [eq']
        exact Rat.le_refl)
    have eight := Rat.mul_le_mul_of_nonneg_right bound (by decide : (0:Rat)≤8)
    apply Rat.le_trans eight
    have m0 : 0≤m := Rat.natCast_nonneg
    have sq0 := Rat.mul_nonneg m0 m0
    dsimp only [D]
    grind

theorem pow_mul_rat {r : Rat} (nonzero : r≠0) (j k : Nat) :
    r^(j*k)=(r^j)^k := by
  have addPow (a c : Nat) : r^(a+c)=r^a*r^c := by
    rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add nonzero,Rat.zpow_natCast,Rat.zpow_natCast]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,addPow,ih,Rat.pow_succ]

theorem tail_cost (q d J : Nat) (large : maskCutoff d≤q) (pos : 0<d) (many : J≤1000*q*q) :
    4*(J:Rat)+1≤(1+scale q*(slack q d/32))^32 := by
  let m := Nat.sqrt q
  let s := scale q
  let r := 4096*(d:Rat)
  let base := 1+s*(slack q d/32)
  let x := (m:Rat)/r
  have ⟨h,low,high⟩ := sqrt_room q d large
  have hm : 10≤m := Nat.le_trans (Nat.le_max_left _ _) h
  have hscale := Nat.le_trans (Nat.le_max_right 10 ((4096*d)^2)) h
  have hcal := Rat.natCast_le_natCast.mpr hscale
  push_cast at hcal
  change r^2≤(m:Rat) at hcal
  have hlow := Rat.natCast_le_natCast.mpr low
  push_cast at hlow
  have m0 : 0<(m:Rat) := Rat.natCast_pos.mpr (by omega)
  have pd : 0<(d:Rat) := Rat.natCast_pos.mpr pos
  have r0 : 0<r := Rat.mul_pos (by decide : (0:Rat)<4096) pd
  have x0 : 0≤x :=
    Rat.mul_nonneg (Rat.le_of_lt m0) (Rat.le_of_lt (Rat.inv_pos.mpr r0))
  have sx : x*r=(m:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt r0)
  have sk : s*(128*(m:Rat))=1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide : (0:Rat)<128) m0))
  have dq : slack q d*(d:Rat)=(q:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt pd)
  have split : (slack q d/32)*32=slack q d := Rat.div_mul_cancel (by decide)
  have xBase : x≤base := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos r0 m0)
    have whole : s*(slack q d/32)*(r*(m:Rat))=(q:Rat) := by
      dsimp only [r]
      grind
    have first : x*(r*(m:Rat))=(m:Rat)*(m:Rat) := by grind
    dsimp only [base]
    rw [Rat.add_mul,Rat.one_mul,whole,first]
    exact Rat.le_trans hlow (by have pp := Rat.mul_pos r0 m0; grind)
  have baseSq : (m:Rat)≤base^2 := by
    have qsq : (m:Rat)≤x*x := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos r0 r0)
      have eq : (x*x)*(r*r)=(m:Rat)*(m:Rat) := by grind
      rw [eq]
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at hcal
      exact Rat.mul_le_mul_of_nonneg_left hcal (Rat.le_of_lt m0)
    rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_trans qsq (RatBounds.square_mono x0 xBase)
  have base0 : 0<base := by
    have s0 := Rat.le_of_lt (scale_positive large)
    have q0 := slack_nonnegative q d pos
    have rev := Rat.mul_nonneg q0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<32)))
    have fallback := Rat.mul_nonneg s0 rev
    dsimp only [base]
    grind
  have boost := DiffuseOwner.rat_pow_mono (Rat.le_of_lt m0) baseSq 16
  change (m:Rat)^16≤(base^2)^16 at boost
  rw [←pow_mul_rat (Rat.ne_of_gt base0)] at boost
  have dim : 4000*q*q+1≤m^16 := by
    have hq := Nat.mul_le_mul high high
    have hFour := Nat.mul_le_mul_left 4000 hq
    have rearr : 4000*((4*m*m)*(4*m*m))=64000*m^4 := by
      rw [show m^4=m*m*m*m by simp [Nat.pow_succ]]
      calc
        _=(4000*4*4)*(m*m*m*m) := by ac_rfl
        _=_ := rfl
    rw [rearr] at hFour
    have ten : 64001≤m^12 := Nat.le_trans (by decide : 64001≤10^12) (Nat.pow_le_pow_left hm 12)
    have new := Nat.mul_le_mul_right (m^4) ten
    have lo : 1≤m^4 := Nat.pow_pos (by omega : 0<m)
    rw [←Nat.pow_add] at new
    have norm : (64001:Nat)*m^4=64000*m^4+m^4 := by rw [show 64001=64000+1 by decide,Nat.add_mul,Nat.one_mul]
    rw [norm] at new
    change 64000*m^4+m^4≤m^16 at new
    rw [←Nat.mul_assoc] at hFour
    exact Nat.le_trans (Nat.add_le_add hFour lo) new
  have target : 4*J+1≤m^16 := by
    have h := Nat.mul_le_mul_left 4 many
    have a : 4*(1000*q*q)=4000*q*q := by ac_rfl
    rw [a] at h
    omega
  have target' := Rat.natCast_le_natCast.mpr target
  push_cast at target'
  exact Rat.le_trans target' boost

/-- All signed upper/lower mask tests on one literal matrix can be
checked jointly, including weighted columns and final subsegments. -/
theorem jointly_checked (b q d : Nat) (σ : Rat) (σRange : 0≤σ ∧ σ≤1)
    (large : maskCutoff d≤q) (pos : 0<d)
    (tests : List (Check b q × Bool)) (many : tests.length≤1000*q*q) :
    ∃ ω∈Coins.outcomes (tape b q), ∀ t∈tests,
      t.1.observed t.2 ω-Coins.expectation (fun _ => σ) (tape b q) (t.1.observed t.2)<slack q d := by
  let C := tests.map fun t => t.1.tail d large pos t.2
  have cert : ∀ g∈C,g.Certified (tape b q) := by
    intro g gm
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp gm
    exact t.1.tail_certified d large pos t.2
  have price : ∀ g∈C,4*(C.length:Rat)+1≤g.cost := by
    intro g gm
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp gm
    change 4*(C.length:Rat)+1≤(1+scale q*(slack q d/32))^32
    have eq : C.length=tests.length := List.length_map _
    rw [eq]
    exact tail_cost q d tests.length large pos many
  obtain ⟨ω,live,checks⟩ := Coins.joint_tails _ (tape b q) (tape_nodup b q)
    (fun _ _ => σRange) C cert price
  exact ⟨ω,live,fun t tm => checks (t.1.tail d large pos t.2) (List.mem_map.mpr ⟨t,tm,rfl⟩)⟩

end BHPT.SmallCore.MaskCoins
