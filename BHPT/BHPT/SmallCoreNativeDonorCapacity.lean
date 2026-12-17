module
public import BHPT.SmallCoreNativeCrossRates
public import BHPT.SmallCoreNativeDispatch

@[expose] public section

/-! One terminal donor height valid in both bin regimes. The integer
rounding uses the extra host vertex. Donors reached by special leaves
and those reached by unrestricted high sites have disjoint palettes. -/
namespace BHPT.SmallCore.Regular
open SafePairs SafePairs.Native MultiLeaf SampleFactorial.Tickets BlockEligibility Assisted
namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- A gap `1/d` for donor rows. The slack is genuine for both
d = 3κ in the far case and d = 10^6 in the near case. -/
structure DonorScale (d : Nat) : Prop where
  positive : 0<d
  thin : 30*(d:Rat)*β≤1
  bound : ∀ x∈Z.chosen.donors.flatten,
    (1+δ)*((G x).size:Rat)≤(1+gap d)*(n:Rat)

def donorHeight (n d : Nat) := n+n/d+1

def DonorLoad (n d count : Nat) : Prop := 10*d*count+12*n≤10*d*n

theorem donor_height_room {n d s z r : Nat}
    (pos : 0<d) (thin : 10*d*s≤n) (spent : DonorLoad n d z)
    (fill : r+s=2*n+1) : donorHeight n d+z≤r := by
  have div : 10*d*(n/d)≤10*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have total : 10*d*(z+n/d+s)≤10*d*n := by
    simp only [Nat.mul_add]
    unfold DonorLoad at spent
    omega
  have h := Nat.le_of_mul_le_mul_left total (Nat.mul_pos (by decide) pos)
  unfold donorHeight
  omega

theorem prior_high_load {n spare d : Nat} (big : 10^9≤n) (s : spare=n/10000)
    (large : 1000000≤d) : DonorLoad n d (n-spare) := by
  have a := Nat.mul_le_mul_right spare large
  have b : spare≤n := by omega
  have c := Nat.mul_le_mul_left (10*d) b
  rw [Nat.mul_assoc 10 d spare] at c
  unfold DonorLoad
  rw [Nat.mul_sub,Nat.mul_assoc 10 d spare]
  omega

theorem donor_pad {d : Nat} (pos : 0<d) :
    (1+gap d)*(n:Rat)≤(donorHeight n d:Rat) := by
  have strict := Rat.natCast_lt_natCast.mpr
    (show n<d*(n/d+1) by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))
  rw [Rat.natCast_mul] at strict
  have inv : gap d*(d:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))
  have gap0 : 0≤gap d := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))
  have padded := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt strict) gap0
  rw [←Rat.mul_assoc,inv,Rat.one_mul,Rat.natCast_add] at padded
  push_cast at padded
  unfold donorHeight
  rw [Rat.add_mul,Rat.one_mul]
  push_cast
  grind

variable {Z} {d : Nat}
theorem DonorScale.fits (s : Z.DonorScale d) (scale : Scale n R δ)
    (i : Fin Z.chosen.donors.length) :
    let t := exactMean (BlockClass.originalBlock G (Z.donorBlock i) (Z.donorRow i).len)
    t+δ*t≤(donorHeight n d:Rat) := by
  intro t
  have r : 0<1+δ := by
    have h := scale.slack
    have q := DiffuseOwner.SampleSchedule.Plan.precision_pos scale.big
    grind
  have h : t≤(1+gap d)*(n:Rat)/(1+δ) := by
    apply DiffuseOwner.exactMean_le _ scale.wpos _
    intro x
    apply Rat.le_of_mul_le_mul_left _ r
    rw [Rat.mul_comm (1+δ) (_ / _),Rat.div_mul_cancel (Rat.ne_of_gt r)]
    exact s.bound _ (List.mem_flatten_of_mem (List.get_mem _ _) (List.get_mem _ _))
  have a := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt r)
  rw [Rat.mul_comm (1+δ) (_ / _),Rat.div_mul_cancel (Rat.ne_of_gt r),Rat.add_mul,Rat.one_mul] at a
  exact Rat.le_trans a (donor_pad s.positive)

theorem DonorScale.thin_fringe (s : Z.DonorScale d) : 10*d*Z.fringeLabels.length≤n := by
  have e := Rat.mul_le_mul_of_nonneg_left Z.fringe_bound
    (show (0:Rat)≤10*(d:Rat) from Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have q := Rat.mul_le_mul_of_nonneg_right s.thin (Rat.natCast_nonneg (a:=n))
  apply Rat.natCast_le_natCast.mp
  push_cast
  grind

theorem DonorScale.room (s : Z.DonorScale d) (host : m+1+p=2*n+1)
    {z : Nat} (paid : DonorLoad n d z) :
    donorHeight n d+z≤Z.regLabels.length :=
  donor_height_room s.positive s.thin_fringe paid (Z.regular_cover_count.trans host)

end Layout
open Layout
namespace Paper
variable {g n m p : Nat} {F : Family g} {D : List (Fin g)}

def farHeight := 3*κ
def nearHeight := 1000000

theorem far_scale (A : Far F D n m R δ farRate terminalFar p) :
    A.plan.DonorScale farHeight := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro x xm
  rw [A.joined.edges]
  have h := Rat.mul_le_mul_of_nonneg_left (A.donors x xm) (by decide +kernel : 0≤1+δ)
  rw [←Rat.mul_assoc] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) Rat.natCast_nonneg)

theorem near_scale (A : Near F D n m R κ δ nearRate p) (s : SortedInput F n m) :
    A.plan.DonorScale nearHeight := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro x _
  have h := Rat.natCast_le_natCast.mpr (s.bounded (A.origins.first x))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (by decide +kernel : 0≤1+δ))
    (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) Rat.natCast_nonneg)

private theorem donor_load_of_coefficient {d z : Nat} {a : Rat}
    (bound : (z:Rat)≤a*(n:Rat)) (small : 10*(d:Rat)*a+12≤10*(d:Rat)) :
    DonorLoad n d z := by
  have u := Rat.mul_le_mul_of_nonneg_left bound
    (show (0:Rat)≤10*(d:Rat) from Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have v := Rat.mul_le_mul_of_nonneg_right small (Rat.natCast_nonneg (a:=n))
  rw [←Rat.mul_assoc] at u
  rw [Rat.add_mul] at v
  unfold DonorLoad
  apply Rat.natCast_le_natCast.mp
  push_cast
  exact Rat.le_trans (Rat.add_le_add_right.mpr u) v

theorem far_special_load {z : Nat}
    (bound : (z:Rat)≤(1-terminalFar/2+terminalFar/10)*(n:Rat)) :
    DonorLoad n farHeight z := donor_load_of_coefficient bound (by decide +kernel)

theorem near_special_load {z : Nat} (bound : (z:Rat)≤51/100*(n:Rat)) :
    DonorLoad n nearHeight z := donor_load_of_coefficient bound (by decide +kernel)

end Paper
end BHPT.SmallCore.Regular
