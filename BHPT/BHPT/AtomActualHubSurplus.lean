module
public import BHPT.AtomHubCopyRejoin
public import BHPT.AtomPocketMerge

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

theorem actual_hub_surplus_from_guard_and_rounding (v0 : 0<v) (B : NativeBank v g)
    (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (k : Nat)
    (O : Fin v→Fin v→Rat) (h : HubPlacement v g) (h0 : 0<h.pins)
    (nd : (H.map hubKey).Nodup) (mem : h∈H)
    (lines : B.lines=(rosterPins H (actualPinMask H old skeleton Z k)).map RosterPin.line)
    (mass : ∀ a∈rosterPins H (actualPinMask H old skeleton Z k),B.mass a.line=rosterBase O a.hub a.tip)
    (C : Rat) (C0 : 0≤C) (abs : ∀ y,Box (O h.site y) C) (norm : anchorSum (O h.site)=(v:Rat))
    (n : Nat) (s ζ : Rat) (s0 : 0<s) (s1 : s≤1) (ζ0 : 0≤ζ) (scale : B.scale=inflation s ζ)
    (guard : ((guardTargets H old skeleton Z k h).length:Rat)*C*(1+ζ)≤ζ/4*(v:Rat))
    (round : (v:Rat)≤ζ/4*((2^n:Nat):Rat)*(h.pins:Rat)) :
    Box ((h.pins:Rat)⁻¹*
      expectation (fun _ => s) (allNativePorts v g) (B.forecast n (rosterHubTest h))-(1+ζ)) (ζ/2) := by
  let U := allNativePorts v g
  have Uod : U.Nodup := addresses_nodup _ _
  have R : forecastReads B.lines (rosterHubTest h)⊆U := fun a _ => address_mem a
  have err := roster_hub_forecast_error v0 B H old skeleton Z k O h nd mem lines mass C C0 abs norm
    n s ζ s0 s1 (by grind) scale U Uod R
  let N := (v:Rat)
  let W := (h.pins:Rat)
  let Q := ((2^n:Nat):Rat)
  let D := ((guardTargets H old skeleton Z k h).length:Rat)
  have bN := Rat.natCast_pos.mpr v0
  have bW := Rat.natCast_pos.mpr h0
  have bQ := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2) (n := n))
  have Nv := Rat.mul_inv_cancel N (Rat.ne_of_gt bN)
  have Wv := Rat.mul_inv_cancel W (Rat.ne_of_gt bW)
  have Qv := Rat.mul_inv_cancel Q (Rat.ne_of_gt bQ)
  have a := Rat.mul_le_mul_of_nonneg_right guard (Rat.le_of_lt (Rat.inv_pos.mpr bN))
  have b := Rat.mul_le_mul_of_nonneg_right round
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr bW)) (Rat.le_of_lt (Rat.inv_pos.mpr bQ)))
  change D*C*(1+ζ)*N⁻¹≤ζ/4*N*N⁻¹ at a
  change N*(W⁻¹*Q⁻¹)≤ζ/4*Q*W*(W⁻¹*Q⁻¹) at b
  let E := N/Q+(1+ζ)*(D*(C*N⁻¹*W))
  have c : (4:Rat)⁻¹+(4:Rat)⁻¹=(2:Rat)⁻¹ := by decide +kernel
  have ag : (1+ζ)*(D*(C*N⁻¹))≤ζ/4 := by
    calc
      _ = D*C*(1+ζ)*N⁻¹ := by grind
      _ ≤ (ζ/4)*N*N⁻¹ := a
      _ = ζ/4 := by rw [Rat.mul_assoc,Nv,Rat.mul_one]
  have ar : W⁻¹*(N/Q)≤ζ/4 := by
    calc
      _ = N*(W⁻¹*Q⁻¹) := by simp only [Rat.div_def]; grind
      _ ≤ ζ/4*Q*W*(W⁻¹*Q⁻¹) := b
      _ = ζ/4 := by grind
  have eg : W⁻¹*((1+ζ)*(D*(C*N⁻¹*W)))=(1+ζ)*(D*(C*N⁻¹)) := by grind
  have fit : W⁻¹*E≤ζ/2 := by
    unfold E
    rw [Rat.mul_add,eg]
    have both := rat_add_le ar ag
    simp only [Rat.div_def] at both ⊢
    grind
  have invBox : Box W⁻¹ W⁻¹ := ⟨by have k := Rat.inv_pos.mpr bW; grind,Rat.le_refl⟩
  have t := invBox.mul err
  let μ := expectation (fun _ => s) U (B.forecast n (rosterHubTest h))
  change Box (W⁻¹*(μ-(1+ζ)*W)) (W⁻¹*E) at t
  change Box (W⁻¹*μ-(1+ζ)) (ζ/2)
  have eq : W⁻¹*(μ-(1+ζ)*W)=W⁻¹*μ-(1+ζ) := by
    calc
      _ = W⁻¹*μ-(1+ζ)*(W*W⁻¹) := by grind
      _ = _ := by rw [Wv,Rat.mul_one]
  rw [eq] at t
  exact ⟨Rat.le_trans (Rat.neg_le_neg fit) t.1,
    Rat.le_trans t.2 fit⟩

theorem eventual_guard_stock_margin (C k : Nat) (M ζ : Rat) (M0 : 0≤M) (ζ0 : 0<ζ) :
    ∃ v₀ : Nat,∀ v≥v₀,∀ (D : Nat),D≤2^(C*(v.log2.log2+1)^k)→
      (D:Rat)*M*(1+ζ)≤ζ/4*(v:Rat) := by
  let A := TerminalMoments.natCeil (4*M*(1+ζ)/ζ)
  have E : 0≤4*M*(1+ζ)/ζ := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) M0) (by grind)) (Rat.le_of_lt (Rat.inv_pos.mpr ζ0))
  have Ae := (TerminalMoments.natCeil_between _ E).1
  obtain ⟨a₀,a⟩ := eventual_sample_scale A
  obtain ⟨q₀,q⟩ := eventual_common_amplification C k
  refine ⟨max 1 (max a₀ q₀),?_⟩
  intro v hv D hD
  have v0 : 0<v := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_max_left ..) hv)
  have av : a₀≤v := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hv
  have qv : q₀≤v := Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) hv
  let b := (sampleScale v:Rat)
  have b0 : 0≤b := Rat.natCast_nonneg
  have bQ : 4*M*(1+ζ)/ζ≤b := Rat.le_trans Ae (Rat.natCast_le_natCast.mpr (a v av))
  have e := Rat.mul_le_mul_of_nonneg_right bQ (Rat.le_of_lt ζ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ζ0)] at e
  have e' := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
  have u : M*(1+ζ)≤(ζ/4)*b := by
    have cv := Rat.mul_inv_cancel (4:Rat) (by decide)
    simp only [Rat.div_def]
    grind
  have bound : (D:Rat)≤b := Rat.natCast_le_natCast.mpr (Nat.le_trans hD (q v qv))
  have p := Rat.mul_le_mul_of_nonneg_right bound (Rat.mul_nonneg M0 (by grind : 0≤1+ζ))
  have c := Rat.mul_le_mul_of_nonneg_left u b0
  have sq : b*b≤(v:Rat) := by
    have b1 := Nat.pow_le_pow_right (sample_scale_pos v) (show 2≤4 by decide)
    have p := Rat.natCast_le_natCast.mpr (Nat.le_trans b1 (sample_scale_fourth v v0))
    simpa only [b,Rat.natCast_pow,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using p
  have t := Rat.mul_le_mul_of_nonneg_left sq
    (Rat.mul_nonneg (Rat.le_of_lt ζ0) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4))))
  simp only [Rat.div_def] at c ⊢
  grind

theorem dyadic_hub_rounding_margin (v P w b D n : Nat) (ζ : Rat) (ζ0 : 0<ζ)
    (min : v≤P*w) (lower : P≤2^(D*b)) (depth : D*b+b≤n)
    (big : 1≤ζ/4*((2^b:Nat):Rat)) :
    (v:Rat)≤ζ/4*((2^n:Nat):Rat)*(w:Rat) := by
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lower)
    (show (0:Rat)≤(w:Rat) from Rat.natCast_nonneg)
  have e : ((2^(D*b):Nat):Rat)≤ζ/4*((2^n:Nat):Rat) := by
    have q := Rat.mul_le_mul_of_nonneg_left big (show 0≤((2^(D*b):Nat):Rat) from Rat.natCast_nonneg)
    have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
      (Nat.pow_le_pow_right (by decide : 0<2) depth))
      (show (0:Rat)≤ζ/4 from Rat.mul_nonneg (Rat.le_of_lt ζ0) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide))))
    simp only [Nat.pow_add,Rat.natCast_mul,Rat.mul_one] at q t
    grind
  have p := Rat.natCast_le_natCast.mpr min
  rw [Rat.natCast_mul] at p
  exact Rat.le_trans p (Rat.le_trans c (Rat.mul_le_mul_of_nonneg_right e Rat.natCast_nonneg))

end BHPT.AtomPrep.PinMerge
