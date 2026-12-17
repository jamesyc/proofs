module
public import BHPT.PathDBandFloor

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

def SampleRoom.raise_reserve {v m t r : Nat} {P τ τ' Δ : Rat}
    (R : SampleRoom v m t r P τ Δ) (h : τ≤τ') (h1 : τ'≤1) :
    SampleRoom v m t r P τ' Δ := by
  rcases R with ⟨z,S,K,p,_,a,b,c,d,e,f,g,i,j,k⟩
  exact ⟨z,S,K,(by grind only),h1,a,b,Rat.le_trans c
    (Rat.mul_le_mul_of_nonneg_right h (by decide +kernel : (0:Rat)≤(8:Rat)⁻¹)),
    d,e,f,g,i,j,k⟩

theorem scale_power_mono {x y : Rat} (x0 : 0≤x) (xy : x≤y) (j : Nat) :
    x^j≤y^j := by
  have y0 := Rat.le_trans x0 xy
  induction j with
  | zero => simp
  | succ j h =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h x0)
      (Rat.mul_le_mul_of_nonneg_left xy (Rat.pow_nonneg y0))

/-- Construct a parameter-only pressure amplifier once a linear
pool and the fixed density floor are known. No host-dependent power
appears in the finite cutoff. -/
theorem fixed_pressure_amp {N : Nat} {w l d R S : Rat}
    (bound : (N:Rat)≤R*(l*w)) (den : 1≤S*d)
    (i j : Nat) :
    ((N^i:Nat):Rat)≤(R^i*S^j)*(l^i*(w^i*d^j)) := by
  have ramp := scale_power_mono Rat.natCast_nonneg bound i
  have den' := scale_power_mono (by decide +kernel : (0:Rat)≤1) den j
  have one (j : Nat) : (1:Rat)^j=1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Rat.pow_succ,ih,Rat.one_mul]
  have power (x y : Rat) (i : Nat) : (x*y)^i=x^i*y^i := by
    induction i with
    | zero => simp only [Rat.pow_zero,Rat.one_mul]
    | succ i ih => rw [Rat.pow_succ,ih,Rat.pow_succ x,Rat.pow_succ y]; grind only
  rw [one,power] at den'
  have x0 := Rat.le_trans (Rat.pow_nonneg (n:=i) (Rat.natCast_nonneg (a:=N))) ramp
  have ext := Rat.mul_le_mul_of_nonneg_left den' x0
  rw [Rat.mul_one] at ext
  have out := Rat.le_trans ramp ext
  rw [power R (l*w),power l w] at out
  rw [Rat.natCast_pow]
  exact Rat.le_trans out (by grind only)

namespace Orders
variable {c d k b : Nat} (U : Orders c d k)

def reserveMinimum := (5/2)/((U.v:Rat)*(U.w:Rat))

theorem reserveMinimum_pos : 0<U.reserveMinimum :=
  Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1)))

theorem reserveMinimum_le_shared (large : U.threshold≤b) : U.reserveMinimum≤U.sharedEF b := by
  let V := (U.v:Rat)*(U.w:Rat)
  let p := U.physicalDensity b
  have vp : 0<V := Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1)
  have pp := (U.path_density_unit large).1
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos vp pp)
  change (5/2)/V*(V*p)≤U.sharedEF b*(V*p)
  rw [U.sharedEF_normalized large,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt vp)]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (U.path_density_unit large).2
    (by decide +kernel : (0:Rat)≤5/2)

theorem e_room_fixed_τ (large : U.threshold≤b) {P Δ : Rat} {C j m t r : Nat}
    (big : eRoomCutoff P U.reserveMinimum Δ C j≤hostOrder b) (Δ0 : 0<Δ) (P1 : 1≤P)
    (m2 : m≤2*hostOrder b) (t2 : t≤hostOrder b*hostOrder b)
    (cap : r≤C*((hostOrder b).log2+1)^j) :
    Nonempty (SampleRoom (hostOrder b) m t r P (U.sharedEF b) Δ) := by
  have lower := U.reserveMinimum_le_shared large
  have upper := U.sharedEF_one large
  obtain ⟨M⟩ := e_room_finite big U.reserveMinimum_pos (Rat.le_trans lower upper) Δ0 P1 m2 t2 cap
  exact ⟨M.raise_reserve lower upper⟩

end Orders
end BHPT.PathCase.StageG
