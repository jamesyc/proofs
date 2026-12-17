module
public import BHPT.PathDRawAligned
public import BHPT.PathCEFixedRooms

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary Engine CPrecharge TerminalMoments

theorem root_budget {N K : Nat} (large : K*K≤N) :
    K*oddRadius N≤2*N := by
  have h : K≤N.sqrt := by
    apply Nat.le_of_not_gt
    intro hn
    have a : N.sqrt+1≤K := by omega
    have r := Nat.mul_le_mul a a
    have s := Nat.lt_succ_sqrt N
    exact Nat.not_le_of_gt s (Nat.le_trans r large)
  have q := Nat.mul_le_mul_right N.sqrt h
  have s := Nat.sqrt_le N
  have sq : N.sqrt≤N := by
    cases t : N.sqrt with
    | zero => omega
    | succ l =>
      have j := Nat.le_mul_of_pos_right (N.sqrt) (by omega : 0<N.sqrt)
      exact (show N.sqrt=l+1 from t) ▸ Nat.le_trans j s
  have kn : K≤N := Nat.le_trans h sq
  unfold oddRadius
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem odd_rate_cutoff {N : Nat} {e : Rat} (e0 : 0<e) :
    let K := natCeil (2/e)
    K*K≤N → (oddRadius N:Rat)≤e*(N:Rat) := by
  intro K h
  have eN := Rat.le_of_lt e0
  have pk : 0≤(2/e:Rat) := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr e0))
  have b := (natCeil_between (2/e) pk).1
  change 2/e≤(K:Rat) at b
  have l := Rat.mul_le_mul_of_nonneg_right b eN
  rw [Rat.div_mul_cancel (Rat.ne_of_gt e0)] at l
  have r := Rat.natCast_le_natCast.mpr (root_budget h)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at r
  have u := Rat.mul_le_mul_of_nonneg_right l (Rat.natCast_nonneg (a:=oddRadius N))
  have z := Rat.mul_le_mul_of_nonneg_left r eN
  grind only

theorem rate_transport {b : Nat} {e ξD : Rat}
    (r : (oddRadius (hostOrder b):Rat)≤e*(hostOrder b:Rat))
    (floor : 11≤e*(hostOrder b:Rat))
    (price : ξD≤e*(hostOrder b:Rat)) :
    let N := (hostOrder b:Rat)
    let ξ := 40*e*N
    let z := e*N
    let E := 40*e*N
    TransportPrices (cOccurrence b) ξ z E ∧
      ξD≤ξ ∧ (((11+6*cOccurrence b : Nat):Rat)+ξD≤ξ) ∧
      (((8*(2*cOccurrence b):Nat):Rat)+ξD≤ξ) ∧
      (((2*(1+cOccurrence b):Nat):Rat)+ξD≤ξ) ∧
      (((cOccurrence b+2*(2*cOccurrence b):Nat):Rat)+ξD≤ξ) := by
  intro N ξ z E
  have h : (cOccurrence b:Rat)≤2*e*(hostOrder b:Rat) := by
    unfold cOccurrence
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    have t := Rat.mul_le_mul_of_nonneg_left r (by decide +kernel : (0:Rat)≤2)
    grind only
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  refine ⟨⟨?_,?_ ,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> dsimp only [N,ξ,z,E] <;> grind only

end BHPT.PathCase.StageG.CPanel
