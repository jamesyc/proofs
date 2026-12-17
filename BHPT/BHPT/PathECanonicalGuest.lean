module
public import BHPT.PathECanonicalWindow

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

/-- Physical free mass of an original seven-edge crop guest.
The six withheld interior labels are still free at the C launch. -/
def sevenFree (b : Nat) := ratio (U.slack b+6*U.rows b) (hostOrder b)

theorem sevenFree_unit (large : U.threshold≤b) :
    U.beforeFree b≤U.sevenFree b ∧ U.sevenFree b≤1 := by
  have n0 : 0<hostOrder b := by unfold hostOrder;omega
  have right := (ratio_one (a:=U.slack b+6*U.rows b) n0 (by
    have q := (U.independent_pairs large).1
    omega)).2
  refine ⟨?_,right⟩
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr n0)
  rw [show U.beforeFree b*(hostOrder b:Rat)=(U.slack b:Rat) from ratio_value n0,
    show U.sevenFree b*(hostOrder b:Rat)=((U.slack b+6*U.rows b:Nat):Rat) from ratio_value n0]
  exact Rat.natCast_le_natCast.mpr (by omega)

def canonicalGuest (b : Nat) : GuestScale :=
  let J := (U.rows b:Rat)
  let Y := (U.short b:Rat)*(U.sevenFree b)^2
  let Z := 2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*U.sevenFree b
  let ε := U.eShapeTick*(hostOrder b:Rat)
  let ε0 := Rat.mul_nonneg (Rat.le_of_lt U.eShapeTick_pos) (Rat.natCast_nonneg (a:=hostOrder b))
  ⟨J,Y,Z,ε,ε,ε,ε,Rat.natCast_nonneg,ε0,ε0⟩

theorem canonical_anchors (large : U.threshold≤b) :
    (U.canonicalGuest b).window.anchors+(U.canonicalGuest b).window.anchorErr≤(hostOrder b:Rat) := by
  let T := U.short b*U.rows b
  let N := (hostOrder b:Rat)
  let u := U.sevenFree b
  let ε := U.eShapeTick
  have u1 := (U.sevenFree_unit large).2
  have n0 : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have t4 : 4*(U.rows b)≤hostOrder b := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 4≤U.v from by have := U.monotone; have := U.constants; omega))
      (Nat.mul_div_le ..)
  have t' := Nat.mul_le_mul t4 t4
  have mm : 16*T≤hostOrder b*hostOrder b := by
    have h : 16*T≤(4*U.rows b)*(4*U.rows b) := by
      unfold T
      rw [show (4*U.rows b)*(4*U.rows b)=16*(U.rows b*U.rows b) by
        rw [show (16:Nat)=4*4 by decide];ac_rfl]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)))
    exact Nat.le_trans h t'
  have sq : 16*(T:Rat)≤N*N := by
    simpa only [N,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr mm
  have eq : 2*(T:Rat)/N*N=2*(T:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt n0)
  have v0 : 0≤2*(T:Rat)/N := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr n0))
  have v := Rat.mul_le_mul_of_nonneg_left u1 v0
  rw [Rat.mul_one] at v
  have cap : 2*((2*(T:Rat)/N)*u)≤N/4 := by
    apply Rat.le_of_mul_le_mul_right _ n0
    have m := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt n0)
    simp only [Rat.div_def] at *
    grind only
  have e := U.eWindowPrices.2.1
  have x := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt n0)
  change (2*(T:Rat)/N*u)+(2*(T:Rat)/N*u)+(ε*N+ε*N)≤N
  simp only [Rat.div_def] at *
  grind only

theorem canonical_e_counts (large : U.threshold≤b) {t : Nat}
    (tm : t≤hostOrder b*hostOrder b) (rounding : 8≤U.eShapeTick*(hostOrder b:Rat)^2)
    {fm fp : Rat} (dialM : 123/100≤fm ∧ fm≤127/100) (dialP : 123/100≤fp ∧ fp≤127/100)
    (k : Option Bool) :
    let Q := U.canonicalGuest b
    let H := Q.window.price fm fp (U.eClipTick*(hostOrder b:Rat)) (U.eClipTick*(t:Rat))
      (eRepairQuota t U.eClipTick) k
    0≤H.pinErr ∧ 0≤H.coreErr ∧ 0≤H.driftErr ∧ H.pinErr≤H.pin ∧ H.coreErr≤H.core ∧
      H.noise (U.sevenFree b*(b:Rat)) (U.paidDensity large)+36*U.ePoolTick≤U.sharedEF b/10 ∧
      2*H.noise (U.sevenFree b*(b:Rat)) (U.paidDensity large)+54*U.ePoolTick≤U.finishTick := by
  have G := U.sevenFree_unit large
  have w := U.eWindowPrices
  have pos := Rat.le_of_lt U.eShapeTick_pos
  have N := Rat.natCast_nonneg (a:=hostOrder b)
  have P := Rat.mul_nonneg pos N
  rcases w with ⟨_,w64,clip0,clipE,_,pin,core,rate,width,_⟩
  exact U.actual_e_count_prices large (U.canonicalGuest b) dialM dialP G.1 G.2
    rfl rfl rfl pos (Rat.le_trans w64 (by decide +kernel)) (Rat.le_of_lt clip0) clipE
    P P Rat.le_refl Rat.le_refl Rat.le_refl Rat.le_refl tm rounding pin core rate width k

end BHPT.PathCase.StageG.Orders
