module
public import BHPT.SolStageTerminalTicks
public import BHPT.TerminalPhysicalDebit

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Binary Coins Nibble PinColor TerminalMoments
variable {K w v A J : Nat} {α ρ μ ζ δ e ε toll γ : Rat}

private theorem terminal_amp0 {α ρ : Rat} (a0 : 0≤α) (p0 : 0<ρ) :
    0≤slotAmplification α ρ :=
  Rat.mul_nonneg (Rat.pow_nonneg a0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos p0)))

private theorem terminal_norm_rows {K : Nat} {α ρ δ e τ : Rat} (δs : δ≤τ) (es : e≤τ) :
    rowError K α ρ δ e≤slotRows K α ρ*τ := by
  unfold rowError slotRows
  rw [Rat.add_mul]
  have a : 3*δ≤3*τ := Rat.mul_le_mul_of_nonneg_left δs (by decide)
  have b := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left es (Rat.natCast_nonneg (a:=2*K+1)))
    (Rat.natCast_nonneg (a:=bulkCatalogueBound K α ρ))
  have c : (bulkCatalogueBound K α ρ:Rat)*(((2*K+1:Nat):Rat)*e)≤
      (bulkCatalogueBound K α ρ:Rat)*((2*K+1:Nat):Rat)*τ := by
    simpa only [Rat.mul_assoc] using b
  exact rat_add_le a c

private theorem terminal_norm_slope {K : Nat} {α ρ μ δ e ε τ : Rat}
    (a0 : 0≤α) (p0 : 0<ρ) (m0 : 0<μ)
    (δs : δ≤τ) (es : e≤τ) (εs : ε≤τ) :
    roleError K α ρ δ e ε μ≤slotRoleSlope K α ρ μ*τ := by
  have a := terminal_norm_rows (K:=K) (α:=α) (ρ:=ρ) δs es
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) p0))
  have b := Rat.mul_le_mul_of_nonneg_left εs p
  have c := Rat.mul_le_mul_of_nonneg_left (rat_add_le a εs) (terminal_amp0 a0 p0)
  have d := Rat.mul_le_mul_of_nonneg_right (rat_add_le (rat_add_le a b) c)
    (Rat.le_of_lt (Rat.inv_pos.mpr m0))
  have aux (R P A M t : Rat) :
      (R+P+A*(R+1))*M*t = (R*t+P*t+A*(R*t+t))*M := by
    calc
      _ = (R+P+A*(R+1))*(M*t) := Rat.mul_assoc ..
      _ = (R+P+A*(R+1))*(t*M) := by rw [Rat.mul_comm M t]
      _ = (R+P+A*(R+1))*t*M := (Rat.mul_assoc ..).symm
      _ = _ := by
        congr 1
        rw [Rat.add_mul,Rat.add_mul,Rat.mul_assoc A, Rat.add_mul (a:=R) (b:=1), Rat.one_mul]
  show _*μ⁻¹≤_
  rw [show slotRoleSlope K α ρ μ*τ=_ from aux _ _ _ _ _]
  exact d


/-- Reuse the genuine pressure precision for the terminal I/J bill;
neither the old-pin charge nor the matching noise needs a second authorization. -/
theorem terminal_bill_precision (E : EdgePrecision w v K A J α ρ μ ζ δ e ε toll)
    (a1 : 1≤α) (ρ0 : 0<ρ) (m0 : 0<μ) (pay : ζ≤γ) :
    roleError K α ρ δ e ε μ≤γ/96 ∧
    ρ⁻¹*toll≤γ/32 ∧
    (BulkDemand.publicCap K α ρ δ e μ+ρ⁻¹*(ρ⁻¹*α))/(w:Rat)≤γ/32 := by
  let q := edgePrecision ζ α ρ A
  let θ := slotTolerance K α ρ μ (q/2)
  let L := slotRoleSlope K α ρ μ
  let W := slotStructuralSurcharge α ρ μ
  have a0 := Rat.le_trans (by decide : (0:Rat)≤1) a1
  have z0 := E.positive
  have r0 := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have m := Rat.le_of_lt (Rat.inv_pos.mpr m0)
  have qden : 0<1+doubleFactor α ρ+(A:Rat) := by
    have d := doubleFactor_pos a1 ρ0
    have hA := Rat.natCast_nonneg (a:=A)
    grind only
  have q0 : 0<q := Rat.mul_pos z0 (Rat.inv_pos.mpr qden)
  have qmax : q≤ζ := by
    have f : 1≤1+doubleFactor α ρ+(A:Rat) := by
      have d := doubleFactor_pos a1 ρ0
      have hA := Rat.natCast_nonneg (a:=A)
      grind only
    have u := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt q0)
    have u' : q*(1+doubleFactor α ρ+(A:Rat))=ζ := Rat.div_mul_cancel (Rat.ne_of_gt qden)
    simpa only [Rat.mul_one,u'] using u
  have R0 : 0<slotRows K α ρ := by
    unfold slotRows
    have u := Rat.mul_nonneg (Rat.natCast_nonneg (a:=bulkCatalogueBound K α ρ))
      (Rat.natCast_nonneg (a:=2*K+1))
    grind only
  have τ1 : θ≤1/slotRows K α ρ := by
    dsimp only [θ,slotTolerance]
    rw [Rat.min_def]
    split <;> grind only
  have τ2 : θ≤((q/2)/40)/(3*L+ρ⁻¹) := by
    dsimp only [θ,slotTolerance,L]
    rw [Rat.min_def]
    split <;> grind only
  have r1 : rowError K α ρ δ e≤1 := by
    have b := terminal_norm_rows (K:=K) (α:=α) (ρ:=ρ) E.total E.localError
    have c := Rat.mul_le_mul_of_nonneg_left τ1 (Rat.le_of_lt R0)
    rw [Rat.div_def,Rat.one_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt R0)] at c
    exact Rat.le_trans b c
  have L0 : 0<L := by
    unfold L slotRoleSlope
    have i := Rat.inv_pos.mpr (Rat.pow_pos (n:=36) ρ0)
    have a := Rat.mul_nonneg (terminal_amp0 a0 ρ0) (show 0≤slotRows K α ρ+1 by grind only)
    exact Rat.mul_pos (by grind only) (Rat.inv_pos.mpr m0)
  have θ0 : 0<θ := slotTolerance_pos K a0 ρ0 m0 (Rat.mul_pos q0 (Rat.inv_pos.mpr (by decide)))
  have Z0 : 0<3*L+ρ⁻¹ := by grind only
  have bounded := Rat.mul_le_mul_of_nonneg_right τ2 (Rat.le_of_lt Z0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt Z0)] at bounded
  have role := terminal_norm_slope (K:=K) a0 ρ0 m0 E.total E.localError E.fence
  have room : 3*roleError K α ρ δ e ε μ≤(q/2)/40 := by
    have h := Rat.mul_le_mul_of_nonneg_left role (show (0:Rat)≤3 by decide)
    have h' := Rat.mul_nonneg (Rat.le_of_lt θ0) r0
    dsimp [L] at bounded h h' ⊢
    grind only
  have tollPay := Rat.mul_le_mul_of_nonneg_left E.fixed r0
  have cancel := Rat.inv_mul_cancel ρ (Rat.ne_of_gt ρ0)
  have tollPay' : ρ⁻¹*toll≤q/40 := by
    unfold slotBankCap at tollPay
    change _≤_ at tollPay
    calc
      _ ≤ ρ⁻¹*(q*ρ/40) := tollPay
      _ = _ := by
        simp only [Rat.div_def]
        have u : ρ⁻¹ * (q * ρ * 40⁻¹) = (ρ⁻¹ * ρ) * (q * 40⁻¹) := by grind only
        rw [u,cancel,Rat.one_mul]
  have sc : BulkDemand.publicCap K α ρ δ e μ+ρ⁻¹*(ρ⁻¹*α)≤W := by
    unfold BulkDemand.publicCap W slotStructuralSurcharge slotAmplification
    exact rat_add_le (Rat.mul_le_mul_of_nonneg_right (rat_add_le Rat.le_refl r1) m) Rat.le_refl
  have K0 : 0<(q/2)/40 := Rat.mul_pos (Rat.mul_pos q0 (Rat.inv_pos.mpr (by decide)))
    (Rat.inv_pos.mpr (by decide))
  have pre : W/((q/2)/40)≤(w:Rat) := by
    refine Rat.le_trans Rat.le_ceil ?_
    rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]
    have h := E.tariff
    change (W/((q/2)/40)).ceil.toNat+1≤w at h
    omega
  have w0 : 0<w := Nat.lt_of_lt_of_le
    (show 0<slotStructuralTariff α ρ μ (q/2) from Nat.succ_pos _) E.tariff
  have wp := Rat.mul_le_mul_of_nonneg_right pre (Rat.le_of_lt K0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt K0)] at wp
  have sc' : (BulkDemand.publicCap K α ρ δ e μ+ρ⁻¹*(ρ⁻¹*α))/(w:Rat)≤(q/2)/40 := by
    have wR := Rat.natCast_pos.mpr w0
    have eq := Rat.div_mul_cancel (a:=BulkDemand.publicCap K α ρ δ e μ+ρ⁻¹*(ρ⁻¹*α)) (Rat.ne_of_gt wR)
    apply Rat.le_of_mul_le_mul_right _ wR
    rw [eq,Rat.mul_comm _ (w:Rat)]
    exact Rat.le_trans sc wp
  constructor
  · simp only [Rat.div_def] at room ⊢
    grind only
  · constructor
    · simp only [Rat.div_def] at tollPay' ⊢
      grind only
    · simp only [Rat.div_def] at sc' ⊢
      grind only

end BHPT.AtomPrep.PinMerge.BulkBoard
