module
public import BHPT.PathENoiseNormalize

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame

theorem GuestScale.window_checks (Q : GuestScale) {N t : Nat}
    {fm fp ε clip price w d A P F τ η : Rat}
    (dialM : 123/100≤fm ∧ fm≤127/100) (dialP : 123/100≤fp ∧ fp≤127/100)
    (ε0 : 0≤ε) (ε1 : ε≤1) (clip0 : 0≤clip) (clipε : clip≤ε)
    (y0 : 0≤Q.Y) (ym : Q.Y≤(N:Rat)) (jm : Q.jobs≤(N:Rat))
    (m0 : 0≤Q.maskErr) (p0 : 0≤Q.endErr) (jErr : Q.jobErr≤ε*(N:Rat))
    (hErr : Q.hitErr≤ε*(N:Rat)) (mErr : Q.maskErr≤ε*(N:Rat))
    (pErr : Q.endErr≤ε*(N:Rat)) (tm : t≤N*N) (rounding : 8≤ε*(N:Rat)^2)
    (pin : P*(N:Rat)≤Q.Z) (core : F*(N:Rat)^2≤Q.jobs*Q.Y) 
    (pinCap : 2*ε≤P) (coreCap : 15*ε≤F)
    (w0 : 0<w) (d0 : 0<d) (d1 : d≤1) (A0 : 0≤A) (amp : (N:Rat)≤A*(w*d))
    (bound : (2*A+17*(A*A))*ε+36*price≤τ/10)
    (width : 2*((2*A+17*(A*A))*ε)+54*price≤η) (k : Option Bool) :
    let H := Q.window.price fm fp (clip*(N:Rat)) (clip*(t:Rat)) (eRepairQuota t clip) k
    0≤H.pinErr ∧ 0≤H.coreErr ∧ 0≤H.driftErr ∧ H.pinErr≤H.pin ∧ H.coreErr≤H.core ∧
      H.noise w d+36*price≤τ/10 ∧ 2*H.noise w d+54*price≤η := by
  let H := Q.window.price fm fp (clip*(N:Rat)) (clip*(t:Rat)) (eRepairQuota t clip) k
  have h := Q.noise_envelope dialM dialP ε0 ε1 clip0 clipε y0 ym jm m0 p0 jErr hErr mErr pErr tm rounding k
  change (0≤H.pinErr ∧ H.pinErr≤2*ε*(N:Rat)) ∧
      (0≤H.coreErr ∧ H.coreErr≤15*ε*(N:Rat)^2) ∧
      (0≤H.driftErr ∧ H.driftErr≤2*ε*(N:Rat)^2) at h
  obtain ⟨⟨hp0,hp⟩,⟨hc0,hc⟩,⟨hg0,hg⟩⟩ := h
  have pz : H.pin=Q.Z := by
    unfold H RawWindow.price GuestScale.window
    simp only [Rat.div_def,Rat.one_mul]
    grind only
  have pinUp := Rat.le_trans hp (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right pinCap Rat.natCast_nonneg) pin)
  have c1 : 1≤coreRate fm fp k := by
    rcases k with _|(_|_) <;> simp only [coreRate] <;> grind only
  have cy : 0≤Q.jobs*Q.Y := Rat.mul_nonneg Q.jobs0 y0
  have core' := Rat.mul_le_mul_of_nonneg_right c1 cy
  rw [Rat.one_mul] at core'
  have coreUp : H.coreErr≤H.core := Rat.le_trans hc (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right coreCap (Rat.pow_nonneg Rat.natCast_nonneg)) (Rat.le_trans core core'))
  have no := H.noise_normalized Rat.natCast_nonneg w0 d0 d1 A0 amp ε0 hp
    (by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using hc)
    (by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using hg)
  exact ⟨hp0,hc0,hg0,pz ▸ pinUp,coreUp,by grind only,
    by have p := Rat.mul_le_mul_of_nonneg_left no (by decide +kernel : (0:Rat)≤2); grind only⟩

end BHPT.PathCase.StageG
