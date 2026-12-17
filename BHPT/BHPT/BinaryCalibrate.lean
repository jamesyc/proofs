module
public import BHPT.BinaryParameters
public import BHPT.BinaryNativeWeights

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble

def twoPathFloor (d : Rat) : Rat := d*d*d*d*d/4
def rawWitnessFloor (d : Rat) : Rat := d*d*d*(nativeReserve d)*(nativeReserve d)/4
def weightCap (d : Rat) : Rat := 4/(d*d*d)

/-- Purely asymptotic parameter choices for the binary terminal proof.
They provide strict slack simultaneously for both the path reversals
and the final exact reservation switches. -/
structure NativeParameters (d : Rat) where
  moveScale : Rat
  switchScale : Rat
  error : Rat
  rowSlack : Rat
  witnessSlack : Rat
  move0 : 0<moveScale
  move1 : moveScale≤1/10
  switch0 : 0<switchScale
  switch1 : switchScale≤1/10
  error0 : 0<error
  error1 : error≤1
  row0 : 0≤rowSlack
  row1 : rowSlack≤1
  witness0 : 0≤witnessSlack
  degree : error+3*error≤moveScale*moveScale
  path : 8*moveScale≤twoPathFloor d-error
  rows : error+error+4*weightCap d*moveScale≤rowSlack
  witness : witnessSlack+error+8*weightCap d*moveScale≤rawWitnessFloor d
  endRows : 2*rowSlack+error≤switchScale*switchScale
  endWitness : 10*switchScale+error≤witnessSlack/2

theorem lower_min_left (a b : Rat) : min a b≤a := by
  rw [Rat.min_def]
  split <;> grind

theorem lower_min_right (a b : Rat) : min a b≤b := by
  rw [Rat.min_def]
  split <;> grind

theorem twoPathFloor_pos {d : Rat} (d0 : 0<d) : 0<twoPathFloor d :=
  Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos d0 d0) d0) d0) d0)
    (Rat.inv_pos.mpr (by decide))

theorem rawWitnessFloor_pos {d : Rat} (d0 : 0<d) : 0<rawWitnessFloor d :=
  Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos d0 d0) d0)
    (nativeReserve_pos d0)) (nativeReserve_pos d0)) (Rat.inv_pos.mpr (by decide))

theorem weightCap_pos {d : Rat} (d0 : 0<d) : 0<weightCap d :=
  Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos d0 d0) d0))

theorem rawWitnessFloor_le_one {d : Rat} (d0 : 0<d) (d1 : d≤1) : rawWitnessFloor d≤1 := by
  have half : (0:Rat)≤(4:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide))
  have hi : (4:Rat)⁻¹≤1 := by
    have eq := Rat.inv_mul_cancel (4:Rat) (by decide)
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<4)
    rw [eq,Rat.one_mul]
    decide
  have rho0 := Rat.le_of_lt (nativeReserve_pos d0)
  have rho1 : nativeReserve d≤1 := by have h := nativeReserve_upper d1; grind
  have d0' := Rat.le_of_lt d0
  have d2 := rat_mul_le_pair d1 d1 d0' (by decide : (0:Rat)≤1)
  have d3 := rat_mul_le_pair d2 d1 d0' (by grind : (0:Rat)≤(1:Rat)*1)
  have w := rat_mul_le_pair (rat_mul_le_pair d3 rho1 rho0 (by grind)) rho1 rho0 (by grind)
  have h := rat_mul_le_pair w hi half (by grind)
  simpa only [rawWitnessFloor,Rat.div_def,Rat.one_mul,Rat.mul_one] using h

theorem native_parameters_exist (d : Rat) (d0 : 0<d) (d1 : d≤1) :
    Nonempty (NativeParameters d) := by
  let P := twoPathFloor d
  let W := rawWitnessFloor d
  let M := weightCap d
  let s := W/100
  let Δ := s*s/4
  let ζ := W/2
  let D := 100*(M+1)
  let u := min (s*s/D) (P/100)
  let ε := min (u*u/100) (s*s/100)
  have P0 : 0<P := twoPathFloor_pos d0
  have W0 : 0<W := rawWitnessFloor_pos d0
  have W1 : W≤1 := rawWitnessFloor_le_one d0 d1
  have M0 : 0<M := weightCap_pos d0
  have inv100 : 0<(100:Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
  have s0 : 0<s := Rat.mul_pos W0 inv100
  have ss : 0<s*s := Rat.mul_pos s0 s0
  have s1 : s≤1/10 := by
    have b := Rat.div_mul_cancel (a := W) (by decide : (100:Rat)≠0)
    change s*100=W at b
    grind
  have posD : 0<D := Rat.mul_pos (by decide) (by dsimp [M]; grind)
  have u0 : 0<u := by
    unfold u
    rw [Rat.min_def]
    split
    · exact Rat.mul_pos ss (Rat.inv_pos.mpr posD)
    · exact Rat.mul_pos P0 inv100
  have ε0 : 0<ε := by
    unfold ε
    rw [Rat.min_def]
    split
    · exact Rat.mul_pos (Rat.mul_pos u0 u0) inv100
    · exact Rat.mul_pos ss inv100
  have Δ0 : 0≤Δ := Rat.le_of_lt (Rat.mul_pos ss (Rat.inv_pos.mpr (by decide)))
  have ζ0 : 0≤ζ := Rat.le_of_lt (Rat.mul_pos W0 (Rat.inv_pos.mpr (by decide)))
  have us := lower_min_left (s*s/D) (P/100)
  have up := lower_min_right (s*s/D) (P/100)
  have εu := lower_min_left (u*u/100) (s*s/100)
  have εs := lower_min_right (u*u/100) (s*s/100)
  have U := Rat.mul_le_mul_of_nonneg_right us (Rat.le_of_lt posD)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt posD)] at U
  change u*D≤s*s at U
  have p100 := Rat.mul_le_mul_of_nonneg_right up (by decide : (0:Rat)≤100)
  rw [Rat.div_mul_cancel (by decide : (100:Rat)≠0)] at p100
  change u*100≤P at p100
  have ss' := Rat.mul_le_mul_of_nonneg_right s1 (Rat.le_of_lt s0)
  have um0 := Rat.mul_nonneg (Rat.le_of_lt u0) (Rat.le_of_lt M0)
  have eq1 : 100*s=W := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by decide : (100:Rat)≠0)
  have epss := Rat.mul_le_mul_of_nonneg_right εs (by decide : (0:Rat)≤100)
  rw [Rat.div_mul_cancel (by decide : (100:Rat)≠0)] at epss
  change ε*100≤s*s at epss
  have epsu := Rat.mul_le_mul_of_nonneg_right εu (by decide : (0:Rat)≤100)
  rw [Rat.div_mul_cancel (by decide : (100:Rat)≠0)] at epsu
  change ε*100≤u*u at epsu
  have Δeq : Δ*4=s*s := Rat.div_mul_cancel (by decide)
  have ζeq : ζ*2=W := Rat.div_mul_cancel (by decide)
  have uq : u≤1/10 := by dsimp [D] at U; grind
  have y := Rat.mul_le_mul_of_nonneg_right uq (Rat.le_of_lt u0)
  refine ⟨⟨u,s,ε,Δ,ζ,u0,uq,s0,s1,ε0,by grind,Δ0,by grind,ζ0,?_,?_,?_,?_,?_,?_⟩⟩
  · grind
  · grind
  · dsimp [D] at U
    grind
  · dsimp [D] at U
    grind
  · grind
  · have q : ζ/2*2=ζ := Rat.div_mul_cancel (by decide)
    grind

end BHPT.TerminalMoments
