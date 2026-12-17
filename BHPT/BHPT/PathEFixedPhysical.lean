module
public import BHPT.PathFixedAmplification
public import BHPT.PathDRawAligned
public import BHPT.PathEPriceFromRoster

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame
variable {c d k b n m t : Nat} (U : Orders c d k)

theorem fixed_e_physical (large : U.threshold≤b)
    (wide : 16*U.w≤hostOrder b)
    (s : EScale b (U.middle b) (U.pending b) n m t)
    {u eps : Rat}
    (t0 : 0<t) (nCap : n≤U.long b*U.long b) (tCap : t≤U.short b*U.rows b)
    (tNear : U.short b*U.rows b≤t+2*hostOrder b)
    (u0 : 0<u) (eps0 : 0≤eps) (eps16 : eps≤1/16)
    (paid : s.d=U.paidDensity large) (tau : s.τ=U.sharedEF b)
    (w : s.w=u*(b:Rat)) (low : s.l=1-eps) (high : s.h=1+eps)
    (jobs : s.Q.jobs=(U.rows b:Rat))
    (mask : s.Q.Y=(U.short b:Rat)*u^2)
    (ends : s.Q.Z=2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*u)
    (center0 : 0≤(b:Rat)*s.z+s.γ/2+s.ε)
    (tilt : (b:Rat)*s.z+s.γ/2+s.ε+((U.middle b:Rat)*(U.pending b:Rat))/4≤(t:Rat)/50)
    (error : U.physicalDensity b*(b:Rat)/2+2*((b:Rat)*s.z+s.γ/2+s.ε)+8*(hostOrder b:Rat)≤
      (b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat))))
    (checks : ∀ fm fp : Rat,s.central fm→s.central fp→∀ k,
      let Q := s.Q.window.price fm fp (s.clip*s.U) (s.clip*s.V) s.r k
      0≤Q.pinErr ∧ 0≤Q.coreErr ∧ 0≤Q.driftErr ∧ Q.pinErr≤Q.pin ∧ Q.coreErr≤Q.core ∧
      Q.noise s.w s.d+36*eps≤s.τ/10 ∧ 2*Q.noise s.w s.d+54*eps≤s.η) :
    ∀ fm fp : Rat,s.central fm→s.central fp→∀ k,
      let Q := s.Q.window.price fm fp (s.clip*s.U) (s.clip*s.V) s.r k
      Q.upper s.w s.d s.l s.h≤1-s.τ ∧ Q.width s.w s.d s.l s.h≤s.η := by
  intro fm fp fM fP j
  let T := U.short b*U.rows b
  have b0 := (U.armNominal large).bn
  have dp := (U.paidDensity_unit large).1
  have tau0 := Rat.le_of_lt (U.sharedEF_positive large)
  have uN := Rat.le_of_lt u0
  have pin : s.Q.window.anchors/2≤u*(T:Rat)/(b:Rat) := by
    change (s.Q.Z+s.Q.Z)/2≤_
    rw [show (s.Q.Z+s.Q.Z)/2=s.Q.Z by simp only [Rat.div_def]; grind only,ends]
    exact U.generic_e_pin_source b0 uN
  have core : s.Q.window.eligible≤u^2*(T:Rat) := by
    change s.Q.jobs*s.Q.Y≤_
    rw [jobs,mask]
    unfold T
    rw [Rat.natCast_mul]
    grind only
  have dial (f : Rat) (h : s.central f) : 123/100≤f ∧ f≤127/100 := by
    have p := Rat.natCast_pos.mpr t0
    let A := ((U.middle b:Rat)*(U.pending b:Rat))/4
    let E := (b:Rat)*s.z+s.γ/2+s.ε
    have A0 : 0≤A := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=U.middle b))
      (Rat.natCast_nonneg (a:=U.pending b))) (by decide +kernel : (0:Rat)≤(4:Rat)⁻¹)
    change Near (f*t) (5*(t:Rat)/4-A) E at h
    change E+A≤(t:Rat)/50 at tilt
    have a := h.up
    have z := h.down
    have low : (123/100)*(t:Rat)≤5*(t:Rat)/4-(t:Rat)/50 := by
      simp only [Rat.div_def]
      grind only
    have high : 5*(t:Rat)/4+(t:Rat)/50≤(127/100)*(t:Rat) := by
      simp only [Rat.div_def]
      grind only
    constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind only
  have hm := dial fm fM
  have hp := dial fp fP
  have ideal := U.e_ideal_on_paid_roster large wide nCap tCap tNear center0 error hm hp fM fP j
  obtain ⟨a,z,p,g,h,i,r⟩ := checks fm fp fM fP j
  rw [w,paid,tau] at i
  rw [w,paid] at r
  dsimp only
  rw [w,paid,tau,low,high]
  exact s.Q.window.fit_from_roster b0 u0 dp j (core_rate_nonneg hm hp j)
    pin core ideal eps0 eps16 tau0 ⟨a,z,p,g,h⟩ i r

end BHPT.PathCase.StageG.Orders
