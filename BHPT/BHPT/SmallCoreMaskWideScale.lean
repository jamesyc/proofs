module
public import BHPT.SmallCoreMaskWideReads

@[expose] public section

/-! One explicit calibration for all basic mask tests and one actual
growing intersection order. The scale uses a dyadic eighth root, so
all arithmetic is rational and the cutoff is a computable Nat. -/
namespace BHPT.SmallCore.MaskCoins.Wide
open SafePairs

def eighthRoot (q : Nat) : Nat := 2^(q.log2/8)
def threshold (d k : Nat) : Nat := 2^(8*max 50 (max (d.log2+1) (10*k)))

theorem eighthRoom (q : Nat) (q0 : 0<q) :
    (eighthRoot q)^8≤q ∧ q≤256*(eighthRoot q)^8 := by
  let j := q.log2/8
  have first : j*8≤q.log2 := Nat.div_mul_le_self _ _
  have eq : (eighthRoot q)^8=2^(j*8) := by unfold eighthRoot; exact (Nat.pow_mul 2 _ _).symm
  have upper : q.log2+1≤j*8+8 := by
    change q.log2+1≤(q.log2/8)*8+8
    have h := Nat.mod_lt q.log2 (by decide : 0<8)
    have x := Nat.mod_add_div q.log2 8
    omega
  refine ⟨?_,?_⟩
  · rw [eq]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) first) (Nat.log2_self_le (by omega))
  · rw [eq,←show 2^8=256 by decide,←Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem eighthLarge {q d k : Nat} (large : threshold d k≤q) :
    2^50≤eighthRoot q ∧ d≤eighthRoot q ∧ 1000^k≤eighthRoot q := by
  let a := max 50 (max (d.log2+1) (10*k))
  have q0 : q≠0 := by
    have h : 0<threshold d k := Nat.pow_pos (by decide)
    omega
  have log := (Nat.le_log2 q0).mpr large
  change 8*a≤q.log2 at log
  have ad : a≤q.log2/8 := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr (Nat.mul_comm _ _ ▸ log)
  have dom : 2^a≤eighthRoot q := Nat.pow_le_pow_right (by decide) ad
  refine ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)) dom,?_,?_⟩
  · have u : d.log2+1≤a := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) u) dom)
  · have u : 10*k≤a := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have h : 1000^k≤(2^10)^k := Nat.pow_le_pow_left (by decide) k
    rw [←Nat.pow_mul] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_right (by decide) u) dom)

def denominator (q : Nat) : Rat := 65536*(eighthRoot q:Rat)^5
def wideScale (q : Nat) : Rat := 1/denominator q
def widePower (k : Nat) : Nat := 64*(k+1)
def wideCap (q k : Nat) : Nat := 44*(k+1)*q
def sigma : Rat := 1/1000

theorem sigma_unit : 0≤sigma ∧ sigma≤1 := by decide +kernel

theorem k_room (q d k : Nat) (large : threshold d k≤q) : k+1≤eighthRoot q := by
  exact Nat.le_trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left (by decide) k) (eighthLarge large).2.2)

theorem denominator_pos (q : Nat) : 0<denominator q := by
  unfold denominator
  have mpos : 0<(eighthRoot q:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  exact Rat.mul_pos (by decide) (Rat.pow_pos mpos)

theorem scale_ratio (q : Nat) : wideScale q*denominator q=1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos q))

theorem wide_scale_pos (q : Nat) : 0<wideScale q :=
  Rat.mul_pos (by decide) (Rat.inv_pos.mpr (denominator_pos q))

def lowMagnitude (q : Nat) : Rat := (eighthRoot q:Rat)^7

theorem slack_waterline (q d k : Nat) (wide : threshold d k≤q) (d0 : 0<d) :
    lowMagnitude q≤slack q d ∧ lowMagnitude q≤(q:Rat)*sigma^k := by
  let m := (eighthRoot q:Rat)
  have Q0 : 0<q := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) wide
  have room := eighthRoom q Q0
  have lower := Rat.natCast_le_natCast.mpr room.1
  push_cast at lower
  change m^8≤(q:Rat) at lower
  have m0 : 0<m := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have p7 := Rat.le_of_lt (Rat.pow_pos (n:=7) m0)
  have B := eighthLarge wide
  constructor
  · have c := Rat.natCast_le_natCast.mpr B.2.1
    change (d:Rat)≤m at c
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr d0)
    have h := Rat.mul_le_mul_of_nonneg_left c p7
    unfold slack lowMagnitude
    change m^7*(d:Rat)≤((q:Rat)/(d:Rat))*(d:Rat)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr d0))]
    rw [←Rat.pow_succ] at h
    exact Rat.le_trans h lower
  · let B₀ : Rat := 1000
    have c := Rat.natCast_le_natCast.mpr B.2.2
    push_cast at c
    change B₀^k≤m at c
    have w : (0:Rat)<B₀ := by decide
    have wp := Rat.pow_pos (n:=k) w
    have rel : ∀ j : Nat, sigma^j*B₀^j=1 := by
      intro j
      induction j with
      | zero => decide +kernel
      | succ j ih =>
        rw [Rat.pow_succ,Rat.pow_succ]
        calc
          _=(sigma^j*B₀^j)*(sigma*B₀) := by grind
          _=1 := by rw [ih,show sigma*B₀=1 by decide +kernel,Rat.one_mul]
    apply Rat.le_of_mul_le_mul_right _ wp
    change m^7*B₀^k≤((q:Rat)*sigma^k)*B₀^k
    rw [Rat.mul_assoc,rel k,Rat.mul_one]
    have h := Rat.mul_le_mul_of_nonneg_left c p7
    rw [←Rat.pow_succ] at h
    exact Rat.le_trans h lower

end BHPT.SmallCore.MaskCoins.Wide
