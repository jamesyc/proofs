module
public import BHPT.BinaryNativeLayout
public import BHPT.BinaryExposureControls

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

/-- The same weights are used before and after direction repair. There
is no re-estimation or resampling of a reserved slot after a switch. -/
def nativeReserve (d : Rat) : Rat := d/4

def nativeWeight (a : EdgeTag v→Fin g→Rat) (d : Rat) (t : EdgeTag v) (i : Fin g) : Rat :=
  (nativeTerm a t i).normalized (nativeEdgeProb a) (nativeReserve d)

theorem nativeReserve_pos {d : Rat} (d0 : 0<d) : 0<nativeReserve d :=
  Rat.mul_pos d0 (Rat.inv_pos.mpr (by decide : (0:Rat)<4))

theorem nativeReserve_upper {d : Rat} (d1 : d≤1) : nativeReserve d≤1/4 := by
  have h := Rat.mul_le_mul_of_nonneg_right d1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
  simpa only [nativeReserve,Rat.div_def,Rat.one_mul] using h

theorem native_weight_nonneg (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) {t : EdgeTag v} (ht : t.1∈R.edges) (i : Fin g) :
    0≤nativeWeight a d t i := by
  have low := (native_probability_bounds L d0 η1 ht i).1
  have sq : 0<d*d/2 := Rat.mul_pos (Rat.mul_pos d0 d0) (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have pd : 0<(nativeTerm a t i).dirProb (nativeEdgeProb a) := by grind
  have h := nativeReserve_upper d1
  have uv : 0<1-nativeReserve d := by grind
  exact Rat.mul_nonneg (raw_nonneg L (Rat.le_of_lt d0) ht i)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos pd uv)))

theorem native_weight_bound (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) {t : EdgeTag v} (ht : t.1∈R.edges) (i : Fin g) :
    nativeWeight a d t i≤(4/(d*d*d))/(v:Rat) := by
  let r := (nativeTerm a t i).dirProb (nativeEdgeProb a)
  let u := 1-nativeReserve d
  have dSq := Rat.mul_pos d0 d0
  have vpos : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt t.arc.1.isLt)
  have sq : 0<d*d/2 := Rat.mul_pos dSq (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have pr : d*d/2≤r := (native_probability_bounds L d0 η1 ht i).1
  have b := nativeReserve_upper d1
  have uhalf : (1:Rat)/2≤u := by dsimp [u]; grind
  have u0 : 0<u := by grind
  have p0 : 0<r := by grind
  have den0 : 0<r*u := Rat.mul_pos p0 u0
  have k := Rat.mul_le_mul_of_nonneg_right pr (Rat.le_of_lt u0)
  have k' := Rat.mul_le_mul_of_nonneg_left uhalf (Rat.le_of_lt sq)
  have power : d*d/4≤r*u := by grind
  have pwr : 0<d*d/4 := Rat.mul_pos dSq (Rat.inv_pos.mpr (by decide : (0:Rat)<4))
  have raw := raw_nonneg L (Rat.le_of_lt d0) ht i
  have bnd := div_le_of_denominator raw pwr power
  have natup : a t i≤1/(d*(v:Rat)) := by
    cases h : eligible Q allow t i
    · rw [L.zero t i h]
      exact Rat.le_of_lt (Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.mul_pos d0 vpos)))
    · exact (L.legal_range t ht i h).2
  have hi := Rat.mul_le_mul_of_nonneg_right natup (Rat.le_of_lt (Rat.inv_pos.mpr pwr))
  have calc' : (1/(d*(v:Rat)))/(d*d/4)= (4/(d*d*d))/(v:Rat) := by
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.inv_inv]
    grind
  change a t i/(r*u)≤_
  rw [←calc']
  exact Rat.le_trans bnd hi

end BHPT.TerminalMoments
