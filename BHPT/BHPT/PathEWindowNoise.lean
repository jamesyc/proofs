module
public import BHPT.PathCEFixedRooms

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame BHPT.TerminalMoments

/-- An explicit envelope for every E tally at once. The separate
pin, core and signed drift powers are retained for normalization.
The rounded repair quota is measured on the actual surviving t. -/
theorem GuestScale.noise_envelope (Q : GuestScale) {fm fp ε clip : Rat} {N t : Nat}
    (dialM : 123/100≤fm ∧ fm≤127/100) (dialP : 123/100≤fp ∧ fp≤127/100)
    (ε0 : 0≤ε) (ε1 : ε≤1) (clip0 : 0≤clip) (clipε : clip≤ε)
    (y0 : 0≤Q.Y) (ym : Q.Y≤(N:Rat)) (jm : Q.jobs≤(N:Rat))
    (m0 : 0≤Q.maskErr) (p0 : 0≤Q.endErr)
    (jErr : Q.jobErr≤ε*(N:Rat)) (hErr : Q.hitErr≤ε*(N:Rat))
    (mErr : Q.maskErr≤ε*(N:Rat)) (pErr : Q.endErr≤ε*(N:Rat))
    (tm : t≤N*N) (rounding : 8≤ε*(N:Rat)^2) (k : Option Bool) :
    let Z := Q.window.price fm fp (clip*(N:Rat)) (clip*(t:Rat)) (eRepairQuota t clip) k
    (0≤Z.pinErr ∧ Z.pinErr≤2*ε*(N:Rat)) ∧
      (0≤Z.coreErr ∧ Z.coreErr≤15*ε*(N:Rat)^2) ∧
      (0≤Z.driftErr ∧ Z.driftErr≤2*ε*(N:Rat)^2) := by
  let S := (N:Rat)
  let E := ε*S
  let C := coreRate fm fp k
  have C0 : 0≤C := core_rate_nonneg dialM dialP k
  have C3 : C≤3 := by unfold C; rcases k with _|(_|_) <;> simp only [coreRate] <;> grind only
  have S0 : 0≤S := Rat.natCast_nonneg
  have E0 : 0≤E := Rat.mul_nonneg ε0 S0
  have E1 : E≤S := by
    simpa only [E,Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right ε1 S0
  have T0 := Rat.natCast_nonneg (a:=t)
  have T2 : (t:Rat)≤S*S := by
    simpa only [S,Rat.natCast_mul] using Rat.natCast_le_natCast.mpr tm
  have clipN := Rat.mul_le_mul_of_nonneg_right clipε S0
  have clipT := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right clipε T0)
    (Rat.mul_le_mul_of_nonneg_left T2 ε0)
  have priceT0 := Rat.mul_nonneg clip0 T0
  have repair := (natCeil_between (clip*(t:Rat)+1) (Rat.add_nonneg priceT0 (by decide +kernel))).2
  have repair₀ := Rat.natCast_nonneg (a:=eRepairQuota t clip)
  have repair' : (eRepairQuota t clip:Rat)≤clip*(t:Rat)+2 := by unfold eRepairQuota; grind only
  have ym0 : 0≤Q.Y+Q.maskErr := Rat.add_nonneg y0 m0
  have cm := Rat.add_nonneg (Rat.mul_nonneg ym0 Q.jobErr0) (Rat.mul_nonneg Q.jobs0 m0)
  have hm := Rat.mul_nonneg ym0 (Rat.add_nonneg Q.hitErr0 Q.hitErr0)
  have core_lower := Rat.mul_nonneg C0 cm
  have drift_lower := Rat.mul_nonneg (by decide +kernel : (0:Rat)≤1/4) hm
  have r₀ : 0≤C*((Q.Y+Q.maskErr)*Q.jobErr+Q.jobs*Q.maskErr) := core_lower
  have one : Q.Y+Q.maskErr≤2*S := by change Q.maskErr≤E at mErr; grind only
  have je := Rat.mul_le_mul_of_nonneg_left jErr ym0
  have jl := Rat.mul_le_mul_of_nonneg_right one E0
  have jtotal := Rat.le_trans je jl
  have me := Rat.mul_le_mul_of_nonneg_left mErr Q.jobs0
  have ml := Rat.mul_le_mul_of_nonneg_right jm E0
  have mtotal := Rat.le_trans me ml
  have sum := rat_add_le jtotal mtotal
  have cr := Rat.mul_le_mul_of_nonneg_right C3 cm
  have cap := Rat.mul_le_mul_of_nonneg_left sum (by decide +kernel : (0:Rat)≤3)
  have hf := Rat.mul_le_mul_of_nonneg_left hErr (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) ym0)
  have hl := Rat.mul_le_mul_of_nonneg_right one (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) E0)
  have htotal : (Q.Y+Q.maskErr)*(Q.hitErr+Q.hitErr)≤4*(S*E) := by
    change Q.hitErr≤E at hErr
    unfold E at hf hl
    grind only
  have hbill := Rat.mul_le_mul_of_nonneg_left htotal (by decide +kernel : (0:Rat)≤1/4)
  have vpos := Rat.mul_nonneg clip0 S0
  have err := Rat.mul_le_mul_of_nonneg_left p0 (by decide +kernel : (0:Rat)≤1/2)
  simp only [GuestScale.window,RawWindow.price]
  change (0≤_ ∧ _≤_) ∧ (0≤_ ∧ _≤_) ∧ (0≤_ ∧ _≤_)
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def] at *
  unfold S E C at *
  constructor
  · constructor <;> grind only
  · constructor <;> constructor <;> grind only

end BHPT.PathCase.StageG
