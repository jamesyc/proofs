module
public import BHPT.PathDTickEnvelope

@[expose] public section

namespace BHPT.PathCase.StageG.Arm.Nominal
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable (M : Nominal)

theorem real_prices_from_tickets {μ ξ pool e A G : Rat}
    {D : Draw M.b M.j M.q M.prior (M.bumped μ) ξ}
    (μ0 : 0≤μ) (pool0 : 0≤pool) (A0 : 0≤A) (G0 : 0<G)
    (a : M.pinTicket μ ξ D.colDebt≤14*μ*(M.b:Rat))
    (r : M.colTicket μ ξ D.colDebt≤18*μ*(M.b:Rat))
    (h : M.hitTicket μ ξ D.rowDebt≤27*μ*(M.b:Rat))
    (v : M.poolTicket μ ξ D.rowDebt≤27*μ*(M.b:Rat))
    (jsize : M.j≤M.b) (qsize : M.q≤M.b) (d1 : M.density≤1)
    (amp : (M.b:Rat)≤A*(M.weight*M.density))
    (fund : (M.b:Rat)≤G*(M.weight*M.density^2))
    (pin : 32*μ*(M.b:Rat)≤2*M.anchor)
    (mix : 99*μ*((M.b:Rat)*(M.b:Rat))≤
      M.hits*(M.vacancy*M.vacancy*(M.j:Rat)))
    (slot : 27*μ*(M.b:Rat)≤M.hits)
    (edge : (64*A+198*(A*A))*μ+36*pool≤e)
    (slotE : 27*A*μ+36*pool≤e)
    (poolM : ((5:Rat)+27*μ*(M.b:Rat))*G≤pool*(M.b:Rat)) :
    M.RealPrices μ ξ D pool e := by
  let B := (M.b:Rat)
  let j := (M.j:Rat)
  let W := M.weight*M.density
  let u := W⁻¹
  let J := (M.weight^2*M.density^2)⁻¹
  let p := M.pinTicket μ ξ D.colDebt
  let c := M.colTicket μ ξ D.colDebt
  let z := M.hitTicket μ ξ D.rowDebt
  have bN := Rat.le_of_lt M.b0
  have j0 : 0≤j := Rat.natCast_nonneg
  have w0 : 0<W := Rat.mul_pos M.weight_pos M.dn
  have ui : 0≤u := Rat.le_of_lt (Rat.inv_pos.mpr w0)
  have ji : 0≤J := Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.pow_pos M.weight_pos) (Rat.pow_pos M.dn)))
  have most : u*B≤A := by
    apply Rat.le_of_mul_le_mul_right _ w0
    change B≤A*W at amp
    have x := Rat.inv_mul_cancel W (Rat.ne_of_gt w0)
    unfold u
    grind only
  have one := Rat.mul_nonneg ui bN
  have sq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right most one) (Rat.mul_le_mul_of_nonneg_left most A0)
  have hit0 : 0≤M.hits := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
    (Rat.le_of_lt M.dn)
  have hit : M.hits≤4*B := by
    have h := Rat.natCast_le_natCast.mpr qsize
    have d := Rat.mul_le_mul_of_nonneg_left d1 (Rat.natCast_nonneg (a:=M.q))
    rw [Rat.mul_one] at d
    unfold hits
    grind only
  have jp := Rat.mul_le_mul_of_nonneg_left h j0
  have cp := Rat.mul_le_mul_of_nonneg_left r hit0
  have pu := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr jsize)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤27) μ0) bN)
  have cu := Rat.mul_le_mul_of_nonneg_right hit
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤18) μ0) bN)
  have ar : p+c≤32*μ*B := by change p≤14*μ*B at a; change c≤18*μ*B at r; grind only
  have jz : j*z+M.hits*c≤99*μ*(B*B) := by
    change j*z≤j*(27*μ*B) at jp
    change M.hits*c≤M.hits*(18*μ*B) at cp
    change j*(27*μ*B)≤B*(27*μ*B) at pu
    grind only
  have pz : M.anchor+M.vacancy*M.terminal*j=2*M.anchor := by unfold anchor endCenter; grind only
  have p1 := Rat.mul_le_mul_of_nonneg_left ar (Rat.mul_nonneg ui (by decide +kernel : (0:Rat)≤2))
  have p2 := Rat.mul_le_mul_of_nonneg_left jz (Rat.mul_nonneg ji (by decide +kernel : (0:Rat)≤2))
  have alt : J*B*B=(u*B)*(u*B) := by
    unfold J u W
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
    grind only
  have q1 := Rat.mul_le_mul_of_nonneg_left most (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤64) μ0)
  have q2 := Rat.mul_le_mul_of_nonneg_left sq (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤198) μ0)
  have edgeLimit : M.edgeNoise p c z≤(64*A+198*(A*A))*μ := by
    have eq1 : (u*2)*(32*μ*B)=64*μ*(u*B) := by grind only
    have eq2 : (J*2)*(99*μ*(B*B))=198*μ*(J*B*B) := by grind only
    rw [eq1] at p1
    rw [eq2,alt] at p2
    unfold edgeNoise
    change u*(2*(p+c)) + J*(2*(j*z+M.hits*c))≤_
    grind only
  have slotLimit : M.slotNoise z≤27*A*μ := by
    have p := Rat.mul_le_mul_of_nonneg_left h ui
    have z' := Rat.mul_le_mul_of_nonneg_left most (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤27) μ0)
    change u*z≤_
    grind only
  refine ⟨Rat.le_trans ar (by rwa [pz]),Rat.le_trans jz mix,Rat.le_trans h slot,
    by grind only,by grind only,?_⟩
  apply Rat.le_of_mul_le_mul_right _ G0
  have a' : 5+M.poolTicket μ ξ D.rowDebt≤5+27*μ*(M.b:Rat) := Rat.add_le_add_left.mpr v
  have a := Rat.mul_le_mul_of_nonneg_right a' (Rat.le_of_lt G0)
  have b := Rat.mul_le_mul_of_nonneg_left fund pool0
  exact Rat.le_trans (Rat.le_trans a poolM) (by grind only)

end BHPT.PathCase.StageG.Arm.Nominal
