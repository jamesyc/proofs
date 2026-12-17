module
public import BHPT.SmallCoreRegularNear
public import BHPT.SmallCoreRegularSortedInput

@[expose] public section

namespace BHPT.SmallCore.Regular
variable {F : Family g} {n m R κ T p : Nat} {δ β β' ε : Rat}

def gap (κ : Nat) := (κ:Rat)⁻¹

/-- All rates fixed before the host order. β is the small (far)
donor rate, β' the larger near rate. The loss of one passive bin and
three extra records is accounted for at the scale ρ=1/R. -/
structure Rates (R κ : Nat) (δ β β' ε : Rat) : Prop where
  big : 1000000≤R
  k0 : 10≤κ
  scale : 600000*BlockClass.precision R≤δ
  budget : 125*δ≤DiffuseOwner.SampleSchedule.sampleAlpha
  step : BlockClass.precision R≤gap κ/32
  thin : 40*BlockClass.theta R≤β
  far : 2*(1+gap κ/8)*β≤gap κ/16
  sparse : 2*ε+BlockClass.precision R+BlockClass.theta R≤β
  near : β+6*gap κ+3*BlockClass.precision R≤β'
  small : 2*β'≤1

def marked (J : Fin g→Bool) := (List.finRange g).filter J

/-- F is the unsorted active-plus-giant family and o is the mass of
unrestricted non-giants. The regular machinery never assumes a pile cap. -/
structure Ledger (F : Family g) (J : Fin g→Bool) (n T o : Nat) (ε : Rat) : Prop where
  bound : ∀ i,sizes F i≤n
  short : ∀ i j,2*sizes F i≤n→2*sizes F j≤n→i=j
  core : ∀ i,J i=false→(F i).coreExcess≤T
  giants : ∀ i,J i=true→n≤2*sizes F i
  full : totalEdges F+o=(2*n+1)*n
  light : ((mass (marked J) (sizes F)+o:Nat):Rat)≤ε*(n:Rat)*(n:Rat)

variable {o : Nat} {J : Fin g→Bool}

theorem Ledger.giant_mass (u : Ledger F J n T o ε) :
    (marked J).length*n≤2*mass (marked J) (sizes F) := by
  have h := DegreeLedger.sum_map_le (marked J) (fun _ => n)
    (fun i => 2*sizes F i) (fun i h => u.giants _ (List.mem_filter.mp h).2)
  change mass _ _≤mass _ _ at h
  rw [mass_const,mass_scale,Nat.mul_comm n] at h
  exact h

def passive (o n : Nat) : Nat := (o+n-1)/n

theorem passive_bounds (o n : Nat) (n0 : 0<n) :
    o≤passive o n*n ∧ passive o n*n<o+n := by
  have l := Nat.div_mul_le_self (o+n-1) n
  have h := Nat.mod_add_div (o+n-1) n
  have s := Nat.mod_lt (o+n-1) n0
  rw [Nat.mul_comm n] at h
  unfold passive
  omega

namespace Rates
variable (r : Rates R κ δ β β' ε)
include r

theorem setup (large : orderBound R≤n) : Scale n R δ :=
  ⟨r.big,r.scale,r.budget,large⟩

theorem order : β≤β' := by
  have z := BlockClass.precision_pos (show 0<R by have t:=r.big;omega)
  have k := r.k0
  have h : 0<gap κ := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))
  have q := r.near
  grind

theorem loss (u : Ledger F J n T o ε) (large : orderBound R≤n) :
    (((marked J).length+passive o n:Nat):Rat)+BlockClass.theta R*(n:Rat)≤β*(n:Rat) := by
  have q := r.setup large
  have h := (passive_bounds o n q.npos).2
  have b := u.giant_mass
  have total : ((marked J).length+passive o n)*n≤2*(mass (marked J) (sizes F)+o)+n := by
    rw [Nat.add_mul]
    omega
  have real := Rat.natCast_le_natCast.mpr total
  have light := u.light
  push_cast at real light
  have n0 := Rat.natCast_pos.mpr q.npos
  have cnt : (((marked J).length+passive o n:Nat):Rat)≤2*ε*(n:Rat)+1 := by
    apply Rat.le_of_mul_le_mul_right _ n0
    push_cast
    grind
  have supply := Rat.mul_le_mul_of_nonneg_right r.sparse (Rat.le_of_lt n0)
  have one := q.precision_n
  grind

theorem passive_small (u : Ledger F J n T o ε) (large : orderBound R≤n) :
    passive o n≤n := by
  have q := r.setup large
  have b := r.loss u large
  have n0 := Rat.natCast_pos.mpr q.npos
  have t0 := Rat.mul_pos (BlockClass.theta_pos q.Rpos) n0
  have k := r.order
  have s := r.small
  have h := Rat.mul_le_mul_of_nonneg_right (show β≤1 by grind) (Rat.le_of_lt n0)
  have d : 0≤((marked J).length:Rat) := Rat.natCast_nonneg
  rw [Rat.natCast_add] at b
  exact Rat.natCast_le_natCast.mp (by grind)

theorem far_room (u : Ledger F J n T o ε) (large : orderBound R≤n)
    (total : m+1+passive o n=2*n+1) :
    Room n m R δ β (passive o n) (marked J).length :=
  ⟨r.setup large,total,r.thin,by have a:=r.order;have b:=r.small;grind,r.loss u large⟩

theorem near_room (u : Ledger F J n T o ε) (large : orderBound R≤n)
    (total : m+1+passive o n=2*n+1) :
    Room n m R δ β' (passive o n) ((marked J).length+(2*(m+1)/κ+3)) := by
  have q := r.setup large
  refine ⟨q,total,Rat.le_trans r.thin r.order,r.small,?_⟩
  have h := r.loss u large
  have k := r.k0
  have k0 := Rat.natCast_pos.mpr (show 0<κ by omega)
  have div : (2*(m+1)/κ)*κ≤6*n := Nat.le_trans
    (Nat.div_mul_le_self _ _) (by have z:=q.npos;omega)
  have cmp : ((2*(m+1)/κ:Nat):Rat)≤6*gap κ*(n:Rat) := by
    have a := Rat.natCast_le_natCast.mpr div
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at a
    have b : gap κ*(κ:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt k0)
    apply Rat.le_of_mul_le_mul_right _ k0
    calc
      _ ≤ 6*(n:Rat) := a
      _ = _ := by rw [Rat.mul_assoc _ (n:Rat),Rat.mul_comm (n:Rat),←Rat.mul_assoc,
        Rat.mul_assoc 6 (gap κ),b,Rat.mul_one]
  have c := Rat.mul_le_mul_of_nonneg_right r.near (Rat.le_of_lt (Rat.natCast_pos.mpr q.npos))
  have one := q.precision_n
  rw [Rat.natCast_add] at h
  simp only [Rat.natCast_add,Rat.natCast_ofNat]
  grind
end Rates

end BHPT.SmallCore.Regular
