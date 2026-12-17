module
public import BHPT.PathDStockFloors

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def dAnchorRate := 2*U.dVacFloor*U.dTermFloor*U.dGuestFloor
def dHitRate := 4*U.dTermFloor*U.dEdgeFloor
def dMixRate := U.dHitRate*(U.dVacFloor^2*U.dGuestFloor)
def dPoolInv := U.poolLin*(U.densityInv*U.densityInv)

private theorem mul_steps {a b c d : Rat}
    (a0 : 0≤a) (c0 : 0≤c) (ab : a≤b) (cd : c≤d) : a*c≤b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab c0)
    (Rat.mul_le_mul_of_nonneg_left cd (Rat.le_trans a0 ab))

theorem d_units_pos :
    0<U.dVacFloor ∧ 0<U.dTermFloor ∧ 0<U.dGuestFloor ∧ 0<U.dEdgeFloor ∧
    0<U.dPoolInv ∧ 0<U.poolEdgeLin := by
  have u := Rat.natCast_pos.mpr U.positive.1
  have v := Rat.natCast_pos.mpr U.positive.2.1
  have w := Rat.natCast_pos.mpr U.positive.2.2.1
  have p : 0<U.poolLin := Rat.mul_pos (by decide +kernel) u
  have D : 0<U.densityInv := Rat.mul_pos (by decide +kernel) (Rat.mul_pos v v)
  have fr : 0<U.freeFloor := Rat.mul_pos (by decide +kernel)
    (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) u))
  exact ⟨Rat.mul_pos fr (by decide +kernel),Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) v),
    Rat.inv_pos.mpr w,Rat.inv_pos.mpr D,Rat.mul_pos p (Rat.mul_pos D D),Rat.mul_pos p D⟩

theorem d_price_units (large : U.threshold≤b) :
    let M := U.armNominal large
    U.dAnchorRate*(b:Rat)≤2*M.anchor ∧
    U.dHitRate*(b:Rat)≤M.hits ∧
    U.dMixRate*((b:Rat)*(b:Rat))≤M.hits*(M.vacancy*M.vacancy*(M.j:Rat)) ∧
    (b:Rat)≤U.poolEdgeLin*(M.weight*M.density) ∧
    (b:Rat)≤U.dPoolInv*(M.weight*M.density^2) := by
  let M := U.armNominal large
  let B := (b:Rat)
  have B0 : 0≤B := Rat.natCast_nonneg
  obtain ⟨vl,tl,jl,dl⟩ := U.d_stock_rates large
  obtain ⟨v0,t0,j0,d0,I0,A0⟩ := U.d_units_pos
  let v := U.dVacFloor
  let t := U.dTermFloor
  let j := U.dGuestFloor
  let d := U.dEdgeFloor
  have jN := Rat.mul_nonneg (Rat.le_of_lt j0) B0
  have pin := mul_steps (Rat.le_of_lt v0) (Rat.mul_nonneg (Rat.le_of_lt t0) jN) vl
    (mul_steps (Rat.le_of_lt t0) jN tl jl)
  have pin' := Rat.mul_le_mul_of_nonneg_left pin (by decide +kernel : (0:Rat)≤2)
  have stock : U.dAnchorRate*B≤2*M.anchor := by
    unfold dAnchorRate
    change v≤M.vacancy at vl
    change j*B≤(M.j:Rat) at jl
    change 2*(v*(t*(j*B)))≤2*(M.vacancy*(M.terminal*(M.j:Rat))) at pin'
    change 2*v*t*j*B≤2*(M.vacancy*(M.terminal*(M.j:Rat)))
    grind only
  have hit0 := mul_steps (Rat.mul_nonneg (Rat.le_of_lt t0) B0) (Rat.le_of_lt d0)
    (Rat.mul_le_mul_of_nonneg_right tl B0) dl
  have hit' := Rat.mul_le_mul_of_nonneg_left hit0 (by decide +kernel : (0:Rat)≤4)
  have hit : U.dHitRate*B≤M.hits := by
    change 4*((t*B)*d)≤4*((M.terminal*B)*M.density) at hit'
    rw [show M.terminal*B=(M.q:Rat) from M.terminals] at hit'
    unfold dHitRate Arm.Nominal.hits
    change 4*t*d*B≤4*(M.q:Rat)*M.density
    grind only
  have V2 := mul_steps (Rat.le_of_lt v0) (Rat.le_of_lt v0) vl vl
  have Vj := mul_steps (Rat.mul_nonneg (Rat.le_of_lt v0) (Rat.le_of_lt v0)) jN V2 jl
  have mix := mul_steps (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt t0)) (Rat.le_of_lt d0)) B0)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt v0) (Rat.le_of_lt v0)) jN) hit Vj
  have mix' : U.dMixRate*(B*B)≤M.hits*(M.vacancy*M.vacancy*(M.j:Rat)) := by
    unfold dMixRate
    change U.dHitRate*B*(v*v*(j*B))≤M.hits*(M.vacancy*M.vacancy*(M.j:Rat)) at mix
    change U.dHitRate*(v^2*j)*(B*B)≤_
    have e : U.dHitRate*(v^2*j)*(B*B)=U.dHitRate*B*(v*v*(j*B)) := by
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      grind only
    rwa [e]
  have nB : B≤(hostOrder b:Rat) := Rat.natCast_le_natCast.mpr (by unfold hostOrder;omega)
  have cap := U.pool_lower_from_free large (l:=1) (by decide +kernel) (U.arm_weight_lower large)
  have cap' : B≤U.poolLin*M.weight := Rat.le_trans nB (by simpa only [poolLin,Rat.one_mul] using cap)
  let D := U.densityInv
  let p := M.density
  have dd : 0<D := Rat.mul_pos (by decide +kernel) (Rat.mul_pos
    (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.1))
  have d1 : 1≤D*p := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.inv_pos.mpr dd)
    change D⁻¹*1≤D⁻¹*(D*p)
    rw [Rat.mul_one,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt dd),Rat.one_mul]
    exact dl
  have prem := Rat.le_trans B0 cap'
  have amp := Rat.mul_le_mul_of_nonneg_left d1 prem
  have a := Rat.le_trans cap' (by simpa only [Rat.mul_one] using amp)
  have dp := Rat.mul_nonneg (Rat.le_of_lt dd) (Rat.le_of_lt M.dn)
  have d2 := Rat.le_trans d1 (by simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right d1 dp)
  have fund := Rat.mul_le_mul_of_nonneg_left d2 prem
  have b' := Rat.le_trans cap' (by simpa only [Rat.mul_one] using fund)
  refine ⟨stock,hit,mix',?_,?_⟩
  · unfold poolEdgeLin; change _≤(U.poolLin*D)*(M.weight*p); grind only
  · unfold dPoolInv; change _≤(U.poolLin*(D*D))*(M.weight*p^2)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind only

end BHPT.PathCase.StageG.Orders
