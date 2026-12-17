module
public import BHPT.SmallCoreOrdinaryNativeReplay
public import BHPT.SmallCoreOrdinaryReplayStock

@[expose] public section

/-! Conservative explicit scalar room for ordinary placements. This
derives the ordinary probability density allowance from the original
RawLedger, and charges the private/busy/contact blacklist separately. -/
namespace BHPT.SmallCore
open Regular

namespace RawLedger
variable {F : Family g} {n spare T₀ T e : Nat}

theorem ordinary_budget (C : RawLedger F n spare T₀ T (gap e)) (ePos : 0<e) :
    e*totalEdges C.ordinary≤n*n := by
  let A := totalEdges C.ordinary
  have a : (A:Rat)≤gap e*(n:Rat)*(n:Rat) :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_add_left _ _)) C.ledger.light
  have ep := Rat.natCast_pos.mpr ePos
  have p := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt ep)
  rw [←Rat.mul_assoc _ (gap e * (n:Rat)),←Rat.mul_assoc _ (gap e)] at p
  unfold gap at p
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ep),Rat.one_mul] at p
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using p)

theorem passive_stock_scale (C : RawLedger F n spare T₀ T (gap e)) (n0 : 0<n)
    (ePos : 0<e) (m : Nat) (me : m≤e) (mn : m≤n) :
    m*passive (totalEdges C.ordinary) n≤2*n := by
  let p := passive (totalEdges C.ordinary) n
  have o := C.ordinary_budget ePos
  have have₁ := Nat.le_trans (Nat.mul_le_mul_right (totalEdges C.ordinary) me) o
  have have₂ := Nat.mul_le_mul_right n mn
  have gp := (passive_bounds (totalEdges C.ordinary) n n0).2
  change p*n<totalEdges C.ordinary+n at gp
  have h := Nat.mul_le_mul_left m (Nat.le_of_lt gp)
  rw [←Nat.mul_assoc,Nat.mul_add] at h
  have hb : (m*p)*n≤(2*n)*n := by rw [Nat.mul_assoc 2 n n]; omega
  exact Nat.le_of_mul_le_mul_right hb n0

end RawLedger

def ordinaryGeometryDen (K : Nat) : Nat := 10^16*K*K

/-- A finite concrete regime supplies the exact β required by the
ordinary replay. No individual contact-ratio or expected-risk premise
is introduced here. -/
theorem ordinary_geometry_density {F : Family g} {n spare T₀ T e : Nat}
    (C : RawLedger F n spare T₀ T (gap e))
    (K floor : Nat) (K0 : 0<K) (eLarge : ordinaryGeometryDen K≤e)
    (nLarge : ordinaryGeometryDen K≤n) (floorRoom : n≤100*floor) :
    ((2*K : Nat):Rat)*(((K*passive (totalEdges C.ordinary) n : Nat):Rat)/(floor:Rat))
      ≤1/1000000000000 := by
  let p := passive (totalEdges C.ordinary) n
  have mPos : 0<ordinaryGeometryDen K := Nat.mul_pos (Nat.mul_pos (by decide) K0) K0
  have n0 := Nat.lt_of_lt_of_le mPos nLarge
  have e0 := Nat.lt_of_lt_of_le mPos eLarge
  have f0 : 0<floor := by omega
  have scale := C.passive_stock_scale n0 e0 (ordinaryGeometryDen K) eLarge nLarge
  change ordinaryGeometryDen K*p≤2*n at scale
  let a := (K*K)*p
  have aScale : ordinaryGeometryDen K*p=(10^16)*a := by
    dsimp only [ordinaryGeometryDen,a]
    simp only [Nat.mul_assoc]
  rw [aScale] at scale
  have ticket : 1000000000000*((2*K)*(K*p))≤floor := by
    have eq : 1000000000000*((2*K)*(K*p))=2000000000000*a := by
      dsimp only [a]
      calc
        _ = (1000000000000*2)*((K*K)*p) := by ac_rfl
        _ = _ := rfl
    rw [eq]
    omega
  have real := Rat.natCast_le_natCast.mpr ticket
  simp only [Rat.natCast_mul] at real
  change (1000000000000:Rat)*(((2:Rat)*(K:Rat))*((K:Rat)*(p:Rat)))≤(floor:Rat) at real
  have fp := Rat.natCast_pos.mpr f0
  have denom : 0<(1000000000000:Rat)*(floor:Rat) := Rat.mul_pos (by decide) fp
  apply Rat.le_of_mul_le_mul_left (c := (1000000000000:Rat)*(floor:Rat)) _ denom
  simp only [Rat.natCast_mul,Rat.div_def]
  change (1000000000000:Rat)*(floor:Rat)*(((2:Rat)*(K:Rat))*((K:Rat)*(p:Rat)*(floor:Rat)⁻¹))
      ≤(1000000000000:Rat)*(floor:Rat)*((1:Rat)*(1000000000000:Rat)⁻¹)
  have lhs : (1000000000000:Rat)*(floor:Rat)*(((2:Rat)*(K:Rat))*((K:Rat)*(p:Rat)*(floor:Rat)⁻¹))=
      ((floor:Rat)*(floor:Rat)⁻¹)*((1000000000000:Rat)*(((2:Rat)*(K:Rat))*((K:Rat)*(p:Rat)))) := by grind
  have rhs : (1000000000000:Rat)*(floor:Rat)*((1:Rat)*(1000000000000:Rat)⁻¹)=
      ((1000000000000:Rat)*(1000000000000:Rat)⁻¹)*(floor:Rat) := by grind
  rw [lhs,rhs,Rat.mul_inv_cancel _ (Rat.ne_of_gt fp),Rat.mul_inv_cancel _ (by decide),Rat.one_mul,Rat.one_mul]
  exact real

/-- A single contact blacklist costs at most n/10000 at this
conservative mixed cutoff, both below and above the p threshold. -/
theorem ordinary_geometry_ban {F : Family g} {n spare T₀ T e : Nat}
    (C : RawLedger F n spare T₀ T (gap e)) (K : Nat) (K0 : 0<K)
    (eLarge : ordinaryGeometryDen K≤e) (nLarge : ordinaryGeometryDen K≤n)
    (freshRoom : 10^37*K≤n) :
    10000*OrdinaryDebit.banAllowance K (passive (totalEdges C.ordinary) n)≤n := by
  let p := passive (totalEdges C.ordinary) n
  have mPos : 0<ordinaryGeometryDen K := Nat.mul_pos (Nat.mul_pos (by decide) K0) K0
  have scale := C.passive_stock_scale (Nat.lt_of_lt_of_le mPos nLarge)
    (Nat.lt_of_lt_of_le mPos eLarge) (ordinaryGeometryDen K) eLarge nLarge
  change ordinaryGeometryDen K*p≤2*n at scale
  change 10000*OrdinaryDebit.banAllowance K p≤n
  unfold OrdinaryDebit.banAllowance
  split
  · rename_i small
    have h := Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)
    have h₁ := Nat.mul_le_mul_left (20000*K) h
    have lhs : 10000*(2*K*p*p)=(20000*K)*(p*p) := by
      calc
        _ = ((10000*2)*K)*(p*p) := by ac_rfl
        _ = _ := rfl
    rw [lhs]
    have rhs : (20000*K)*((10^16)*(10^16))≤10^37*K := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (by decide +kernel)
    exact Nat.le_trans h₁ (Nat.le_trans rhs freshRoom)
  · let a := (K*K)*p
    have s : ordinaryGeometryDen K*p=(10^16)*a := by
      dsimp only [ordinaryGeometryDen,a]
      simp only [Nat.mul_assoc]
    rw [s] at scale
    have lhs : 10000*(200*K*K*p)=2000000*a := by
      dsimp only [a]
      calc
        _ = (10000*200)*((K*K)*p) := by ac_rfl
        _ = _ := rfl
    rw [lhs]
    omega

namespace OrdinaryReplay
variable {F : Family g} {w K p : Nat} {base : Graph w} {zone : List (Fin w)}
    {row : Fin g→List (Edge w)} {slots : ∀ i,OrdinarySlots (F i) K (row i).length}
    {own : (i : Fin g) → Edge (F i).order→Bool}

theorem State.other_ban_bound {s : Nat} (Q : State (p:=p) base zone row slots own s)
    (privateLabels : List (Fin w)) (threshold : Nat) (positive : 0<threshold) :
    (privateLabels++Q.debit.busy threshold).length≤
      privateLabels.length+(2*totalEdges F)/threshold := by
  rw [List.length_append]
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Nat.mul_comm]
  exact Q.busy_stock threshold

end OrdinaryReplay
end BHPT.SmallCore
