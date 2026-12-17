module
public import BHPT.PathProgramEndpointCenters
public import BHPT.PathChestApprox

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

/-- A rank at most two conditioned guest column loses at most two
copies of the already-charged slot cushion. -/
theorem recenter_endpoint_power {F a w : Rat} (F0 : 0≤F) (a0 : 0≤a) (F1 : F+a≤1)
    (w0 : 0≤w) (r : Nat) (rank : r≤2) :
    Near (w*(F+a)^r) (w*F^r) (2*w*a) := by
  have F1' : F≤1 := by grind only
  have N0 := Rat.add_nonneg F0 a0
  have e : Near ((F+a)^r) (F^r) (2*a) := by
    have cases_r : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases cases_r with rfl|rfl|rfl
    · simp only [Rat.pow_zero]; exact (Near.refl 1).grow (Rat.mul_nonneg (by decide) a0)
    · simp only [Rat.pow_one];constructor <;> grind only
    · rw [Rat.pow_succ,Rat.pow_one,Rat.pow_succ,Rat.pow_one]
      have j : (F+a)*(F+a)-F*F=a*((F+a)+F) := by grind only
      have lo := Rat.mul_nonneg a0 (Rat.add_nonneg N0 F0)
      have hi := Rat.mul_le_mul_of_nonneg_left (rat_add_le F1 F1') a0
      constructor <;> grind only
  have h := e.scale w0
  rw [show w*(2*a)=2*w*a by grind only] at h
  exact h

/-- The initial marked row observes N−1 rather than N other hosts.
Pay only this literal diagonal loss, not a fresh concentration error. -/
theorem recenter_endpoint_diagonal {N M : Nat} (N0 : 0<N) (mass : M≤3*N)
    {d : Rat} (d0 : 0≤d) (d1 : d≤1) :
    Near (d*((N-1:Nat):Rat)*(M:Rat)/(N:Rat)) (d*(M:Rat)) 3 := by
  have v0 := Rat.natCast_pos.mpr N0
  have e : ((N-1:Nat):Rat)=(N:Rat)-1 := by
    have t := congrArg (fun k : Nat=>(k:Rat)) (show N-1+1=N by omega)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at t
    grind only
  have l : d*((N-1:Nat):Rat)*(M:Rat)/(N:Rat) =
    d*(M:Rat)-d*(M:Rat)/(N:Rat) := by
    rw [e]
    have t : d*((N:Rat)-1)*(M:Rat)=(d*(M:Rat))*(N:Rat)-d*(M:Rat) := by grind only
    rw [t,Rat.div_def,Rat.div_def]
    rw [show ((d*(M:Rat))*(N:Rat)-d*(M:Rat))*((N:Rat)⁻¹) =
      (d*(M:Rat))*((N:Rat)*(N:Rat)⁻¹)-(d*(M:Rat))*((N:Rat)⁻¹) from by grind only]
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt v0),Rat.mul_one]
  have m : (M:Rat)≤3*(N:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using (Rat.natCast_le_natCast.mpr mass)
  have p : 0≤d*(M:Rat)/(N:Rat) := Rat.mul_nonneg
    (Rat.mul_nonneg d0 Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  have q : d*(M:Rat)/(N:Rat)≤3 := by
    apply Rat.le_of_mul_le_mul_right _ v0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt v0)]
    have h := Rat.mul_le_mul_of_nonneg_right d1 (Rat.natCast_nonneg (a:=M))
    rw [Rat.one_mul] at h
    exact Rat.le_trans h m
  rw [l]
  constructor <;> grind only

end BHPT.PathCase.StageG.CPanel
