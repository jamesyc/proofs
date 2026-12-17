module
public import BHPT.AtomHubSurplus

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

theorem actual_hub_depth_amplifier (D n d : Nat) :
    let Q := (2^n:Nat)
    let K := copyConeBudget Q n d
    let A := bulkReadAmplifier 2 0 D n d
    2≤A ∧ D*K≤A ∧ Q*K*(2*Q)≤A := by
  let r := n*(d+1)
  let q := 2^n
  let k := (2*q+1)^r
  let z := (2*q+1)^(r+2)
  let x := 3*(2*(D+1)^(4*(r+1)))
  change 2≤x*z ∧ D*k≤x*z ∧ q*k*(2*q)≤x*z
  have a : 0<(D+1)^(4*(r+1)) := Nat.pow_pos (by omega)
  have b : 0<z := Nat.pow_pos (by omega)
  have x2 : 2≤x := by
    dsimp only [x]
    omega
  have dx : D≤x := by
    have d1 : D+1≤(D+1)^(4*(r+1)) := by
      calc
        _ = (D+1)^1 := (Nat.pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [x]
    omega
  have kz : k≤z := Nat.pow_le_pow_right (by omega) (by omega)
  have qz : q*k*(2*q)≤z := by
    have p : q≤2*q+1 := by omega
    have h : 2*q≤2*q+1 := by omega
    calc
      _ ≤ (2*q+1)*(k*(2*q+1)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul p (Nat.mul_le_mul_left _ h)
      _ = _ := by unfold z k; simp only [Nat.pow_succ]; ac_rfl
  exact ⟨Nat.le_trans x2 (Nat.le_mul_of_pos_right _ b),Nat.mul_le_mul dx kz,
    Nat.le_trans qz (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem installed_hub_sample_fit (B : NativeBank v g) (H : List (HubPlacement v g))
    (M : HubPlacement v g→Fin v→Bool) (O : Fin v→Fin v→Rat)
    (h : HubPlacement v g) (hPos : 0<h.pins) (v0 : 0<v)
    (nd : (H.map hubKey).Nodup) (mem : h∈H) (C : Rat) (C0 : 0≤C)
    (lines : B.lines=(rosterPins H M).map RosterPin.line)
    (mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
    (cap : ∀ y,M h y=true→O h.site y≤C)
    (n d D S : Nat) (S0 : 0<S) (Sbig : B.scale*C≤(S:Rat)) (pinFloor : v≤D*h.pins)
    (small : bulkReadAmplifier 2 0 D n d*S≤sampleScale v) :
    let Q := sampleScale v
    let U := allNativePorts v g
    let X := rosterHubOffer h hPos
    VerifiedReadBudget U (X.outerRows B n) Q ∧
      ∀ keep,let T := B.hubOfferTest n keep X
        TupleCreditFits Q (T.rowCredit (2^n) n d,T.totalCredit (2^n) n d) := by
  let A := bulkReadAmplifier 2 0 D n d
  let Z := A*S
  have Z0 : 0<Z := Nat.mul_pos (bulk_read_amplifier_pos ..) S0
  have A0 : 0<A := bulk_read_amplifier_pos ..
  let B₁ := B.scale*C
  let U := allNativePorts v g
  let K := (copyConeBudget (2^n) n d:Rat)
  let X := rosterHubOffer h hPos
  have bc : 0≤B₁ := Rat.mul_nonneg B.scale_nonneg C0
  have b2 : 2≤(A:Rat) := by
    have p := Rat.natCast_le_natCast.mpr (actual_hub_depth_amplifier D n d).1
    simpa only [Rat.natCast_ofNat] using p
  have s1 : 1≤(S:Rat) := by
    have p := Rat.natCast_le_natCast.mpr S0
    rwa [show ((Nat.succ 0:Nat):Rat)=1 by decide +kernel] at p
  have k0 : 0≤K := Rat.natCast_nonneg
  have zCast : (Z:Rat)=(A:Rat)*(S:Rat) := Rat.natCast_mul _ _
  have z2 : 2*B₁≤(Z:Rat) := by
    rw [zCast]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left Sbig (by decide)) (
      Rat.mul_le_mul_of_nonneg_right b2 Rat.natCast_nonneg)
  have zs : B₁≤(Z:Rat) := by grind
  have iq := installed_hub_outer_credits B H M O h hPos v0 nd mem C C0 lines mass cap n U
    (addresses_nodup ..)
  have p0 : 0≤B₁/(v:Rat) :=
    Rat.mul_nonneg bc (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have w : B₁/(v:Rat)≤(Z:Rat)/(v:Rat) :=
    Rat.mul_le_mul_of_nonneg_right zs (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have f := sample_amplification_fits v Z v0 Z0 small _ _ (Rat.mul_nonneg (by decide) bc) w z2
  refine ⟨read_budget_of_envelope U (X.outerRows B n) _ _ _ p0 iq.1 iq.2 f,?_⟩
  intro keep
  let T := B.hubOfferTest n keep X
  have ib := installed_hub_inner_credits B H M O h hPos v0 nd mem C C0 lines mass cap n d keep
  have r₀ : (v:Rat)*(h.pins:Rat)⁻¹≤(D:Rat) := by
    have p := Rat.natCast_le_natCast.mpr pinFloor
    rw [Rat.natCast_mul] at p
    have r := Rat.mul_le_mul_of_nonneg_right p X.unit_nonneg
    change (v:Rat)*(h.pins:Rat)⁻¹≤(D:Rat)*(h.pins:Rat)*(h.pins:Rat)⁻¹ at r
    rwa [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hPos)),Rat.mul_one] at r
  have r : T.rowCredit (2^n) n d≤(Z:Rat)/(v:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),ib.1,zCast]
    have p := Rat.mul_le_mul_of_nonneg_left r₀ k0
    have q := Rat.natCast_le_natCast.mpr (actual_hub_depth_amplifier D n d).2.1
    change ((D*copyConeBudget (2^n) n d:Nat):Rat)≤(A:Rat) at q
    rw [Rat.natCast_mul] at q
    have r := Rat.mul_le_mul_of_nonneg_left s1 (show 0≤(A:Rat) from Rat.natCast_nonneg)
    grind
  have t : T.totalCredit (2^n) n d≤(Z:Rat) := by
    let Q := ((2^n:Nat):Rat)
    have hq : Q*K*(2*Q)≤(A:Rat) := by
      have p := Rat.natCast_le_natCast.mpr (actual_hub_depth_amplifier D n d).2.2
      simpa only [Q,K,A,Rat.natCast_mul,Rat.natCast_ofNat] using p
    have q0 : 0≤Q*K*(2*Q) := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤Q from Rat.natCast_nonneg) k0)
      (Rat.mul_nonneg (by decide) (show 0≤Q from Rat.natCast_nonneg))
    have z := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right Sbig q0)
      (Rat.mul_le_mul_of_nonneg_left hq (show (0:Rat)≤(S:Rat) from Rat.natCast_nonneg))
    rw [zCast]
    exact Rat.le_trans ib.2 (by grind)
  exact sample_amplification_fits v Z v0 Z0 small _ _
    (Rat.mul_nonneg Rat.natCast_nonneg T.bound0) r t

end BHPT.AtomPrep.PinMerge
