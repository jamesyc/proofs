module
public import BHPT.PhysicalGaugeBase

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble FamilyAnchorState AtomDecomposition Binary Expansion TerminalMoments
variable {K c marked R D Q x N : Nat} {α ρ C F p B : Rat}

/-- The palette, matching and weighted ledgers share one width. No rate
in the calibration list depends on the host order or its observed tape. -/
structure JointWidth (K c marked D Q x N : Nat) (α ρ C F p B : Rat) : Prop where
  board : bulkCatalogueBound K α ρ≤N
  spoke : C^5*(α^3*C)≤(N:Rat)
  degree : 2*(D+1)*Q≤N
  interior : 4*p^2*ρ⁻¹*ρ⁻¹≤(N:Rat)
  primary : 2*(2*F*(C+ρ⁻¹)^2)≤(N:Rat)
  pair : ((2*(D+1):Nat):Rat)*(α*(Q:Rat)*ρ⁻¹)≤(N:Rat)
  spine : ((2*x:Nat):Rat)*(24*Scaffold.gateCost C α ρ)≤(N:Rat)
  link : (Q:Rat)*ρ⁻¹≤(N:Rat)
  paint : 2*C^2≤(N:Rat)
  base : ((2*x:Nat):Rat)*(24*C^4)≤(N:Rat)
  room : 6*α/ρ≤(N:Rat)
  weight : (Q:Rat)*(α^3*ρ⁻¹)≤(N:Rat)
  bill : 2*(D+1)*(24*Q)≤N
  rad : 2*(2*(D+1))≤N
  low : 6≤N
  atoms : 2*K+2≤N
  marks : 2*marked≤N
  norm : B≤(N:Rat)
  wo : D+3≤N
  wg : x+1≤N
  quota : Q+1≤N

set_option maxHeartbeats 1600000 in
theorem joint_width (h : CalibratedBase K c marked R α ρ C F)
    (deg : D+1≤R) (q : Q≤R) (gate : x≤R)
    (p0 : 0≤p) (pr : p≤α) (ρ0 : 0<ρ) (fee : 3+2*B≤(c:Rat)) :
    JointWidth K c marked D Q x (R^3) α ρ C F p B := by
  have lo := h.low
  have work (y : Nat) (a : Rat) (b : y≤R) (e : a≤(R:Rat)) :=
    cubic_calibration lo deg q b e
  obtain ⟨top,_,_,spokes,deep,dble⟩ := work 0 _ (Nat.zero_le _) h.spoke
  have one (a : Rat) (m : a≤(R:Rat)) := (work 0 a (Nat.zero_le _) m).2.2.2.1
  have two (a : Rat) (m : a≤(R:Rat)) := (work x a gate m).2.2.1
  have quo (a : Rat) (m : a≤(R:Rat)) := (work Q a q m).2.2.1
  have inv : 0≤ρ⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have square : p^2≤α^2 := by
    have m := Rat.mul_le_mul_of_nonneg_right pr p0
    have n := Rat.mul_le_mul_of_nonneg_left pr (Rat.le_trans p0 pr)
    exact Rat.le_trans (by grind only) (Rat.le_trans m (Rat.le_trans n (by grind only)))
  have t : 4*p^2≤4*α^2 := Rat.mul_le_mul_of_nonneg_left square (by decide)
  have interior := one _ h.interior
  have pay : B≤(R:Rat) := by
    have f := Rat.natCast_le_natCast.mpr h.depth
    have c0 : (0:Rat)≤(c:Rat) := Rat.natCast_nonneg
    grind only
  have z := h.atoms
  have m := h.marks
  have b := h.board
  have l := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right (D+1) (show 2≤48 by decide))
  refine ⟨by omega,spokes,Nat.le_trans l top,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right t inv) inv) interior,
    one _ h.primary,?_,?_,?_,one _ h.paint,?_,one _ h.degree,?_,?_,by omega,by omega,by omega,
    by omega,one _ pay,by omega,by omega,by omega⟩
  · rw [Rat.natCast_mul,Rat.natCast_ofNat]
    exact Rat.le_trans (by grind only) (work (D+1) _ deg h.pair).2.1
  · rw [Rat.natCast_mul,Rat.natCast_ofNat]
    exact Rat.le_trans (by grind only) (two _ h.spine)
  · rw [Rat.mul_comm]; exact quo _ h.link
  · rw [Rat.natCast_mul,Rat.natCast_ofNat]
    exact Rat.le_trans (by grind only) (two _ h.base)
  · rw [Rat.mul_comm]; exact quo _ h.weight
  · rwa [show 2*(D+1)*(24*Q)=48*(D+1)*Q by grind only]

end BHPT.AtomPrep.Decomp.Stage
