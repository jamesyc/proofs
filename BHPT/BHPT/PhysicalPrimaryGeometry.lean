module
public import BHPT.PhysicalPrimaryResidual

@[expose] public section

/-! A single dyadic precision and two family sizes. The wide
one-step alarm and its inverse temperature are chosen before K.
The small multi-hop menu is billed on the same dyadic scale. -/
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion

variable {v L χ c Q s K w D r h : Nat}

def screenFactor (χ c Q : Nat) : Nat :=
  2^(2*χ) + 4*2^χ*Q + 4*2^χ*c

theorem screen_billed (density : 5≤χ) (room : 14*2^(2*χ)≤v)
    (small : h*screenFactor χ c Q≤v) :
    Screen v h χ ∧ 4*h*Q≤blockSize v χ ∧ 4*2^χ*h*c≤v ∧ h≤blockSize v χ := by
  have p : 0<2^χ := Nat.pow_pos (by decide)
  have p' : 0<2^(2*χ) := Nat.pow_pos (by decide)
  unfold screenFactor at small
  rw [Nat.mul_add,Nat.mul_add] at small
  have a : h*2^(2*χ)≤v := by omega
  have u : h*2^χ≤v := Nat.le_trans (Nat.mul_le_mul_left h
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) a
  refine ⟨⟨density,(Nat.le_div_iff_mul_le p').mpr a,room⟩,(Nat.le_div_iff_mul_le p).mpr ?_,?_,
    (Nat.le_div_iff_mul_le p).mpr u⟩
  · have b : h*(4*2^χ*Q)≤v := by omega
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using b
  · have b : h*(4*2^χ*c)≤v := by omega
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using b

def longMenu (v L : Nat) := 5*thinLoad v L

theorem capture_tall (p : 0<L) (wide : L≤v)
    (size : 10*screenFactor χ c Q≤L) :
    longMenu v L * screenFactor χ c Q ≤ v := by
  have n := Nat.le_trans (Nat.mul_le_mul_left (thinLoad v L) size) (thin_bounds p wide).2.2
  rw [←Nat.mul_assoc,Nat.mul_comm _ 10,Nat.mul_assoc] at n
  rw [longMenu,Nat.mul_assoc]
  omega

theorem capture_room (p : 0<L) (small : (D+1)^r*L≤v) :
    (D+1)^r+(thinLoad v L + thinLoad v L)+(thinLoad v L + thinLoad v L)≤longMenu v L := by
  have a := (Nat.le_div_iff_mul_le p).mpr small
  unfold longMenu thinLoad
  omega


def primaryCutoff (K c s Q₀ χ : Nat) (C τ : Rat) :=
  let m := Q₀*s+1
  max (max (14*2^(2*χ)) (2^((5*K+1)*(14*m+2)*s)))
    (max (priceLimit 4 24 48 τ (C^3))
      (max (nativeSignedCutoff 4 τ (pairCharge (5*K) c 1))
        (nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3)))))

theorem primary_from_cutoff {C δ ζ τ : Rat} {Q₀ t : Nat} (density : 5≤χ)
    (mark : 3+96*δ≤(Q₀:Rat)) (p : 0<L) (wide : L≤v)
    (size : 10*screenFactor χ c Q₀≤L)
    (s0 : 0<s) (τ0 : 0<τ) (rich : (8+3*loadMultiple c)*L≤w)
    (ball : (D+1)^r*L≤v) (bits : ((48*(D+1)*Q:Nat):Rat)≤ζ*((2^t:Nat):Rat))
    (big : primaryCutoff K c s Q₀ χ C τ≤v) :
    PrimaryScale v w K Q D r (Q₀*s+1) s Q₀ (longMenu v L) χ L c t C δ ζ τ := by
  simp only [primaryCutoff,Nat.max_le] at big
  obtain ⟨⟨room,high⟩,gate,host,direct⟩ := big
  have a := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le p wide))).mpr high
  have b : v.log2 ≤ v.log2^2 := by
    rw [Nat.pow_two]
    by_cases z : v.log2=0
    · rw [z];exact Nat.zero_le _
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)
  obtain ⟨scr,mesh,mask,_⟩ := screen_billed density room (capture_tall p wide size)
  have early : 6≤v := by
    have h : 0<2^(2*χ) := Nat.pow_pos (by decide)
    omega
  exact ⟨early,mark,Nat.le_succ _,s0,Nat.succ_pos _,Nat.le_trans a b,bits,scr,mesh,mask,
    rich,capture_room p ball,τ0,gate,host,direct⟩

end BHPT.AtomPrep.Decomp.Stage
