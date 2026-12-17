module
public import BHPT.SmallCoreActualDispatch
public import BHPT.SmallCoreAssistedSmallConcrete

@[expose] public section

namespace BHPT.SmallCore.Regular
open Layout Assisted SafePairs SafePairs.Native Paper
namespace Paper

/-- Shared physical invoice cap; the bank has already reserved the whole
half-height wave and this number of preliminary charges on each label. -/
def actualOldSlack (n : Nat) : Nat := n/(100*κ)

private theorem initial_donor_room {n k : Nat} (nk : n≤k) :
    actualOldSlack n+k/2≤k := by
  have a : 2≤100*κ := by decide +kernel
  have e := Nat.le_trans (Nat.mul_le_mul_right (actualOldSlack n) a)
    (show (100*κ)*actualOldSlack n≤n from Nat.mul_div_le ..)
  have h := Nat.mul_div_le k 2
  omega

theorem actual_far_debit {n : Nat} (big : 2*10^220≤n) :
    actualOldSlack n+actualFarK n/2≤actualFarK n ∧
      Layout.DonorLoad n farHeight (actualOldSlack n+actualFarK n/2) := by
  let q := n/κ
  let t := actualOldSlack n
  let k := actualFarK n
  let Z := t+k/2
  have qn : q≤n := Nat.div_le_self ..
  have defK : k+q=2*n := Nat.sub_add_cancel (by omega)
  have nk : n≤k := by omega
  refine ⟨initial_donor_room nk,?_⟩
  have h := Nat.mul_div_le k 2
  have low : n≤κ*q+κ := by
    have a := Nat.mod_add_div n κ
    have b := Nat.mod_lt n (by decide +kernel : 0<κ)
    change n%κ+κ*q=n at a
    omega
  have p := Nat.mul_le_mul_left 30 low
  rw [Nat.mul_add,←Nat.mul_assoc] at p
  have tpay : (100*κ)*t≤n := Nat.mul_div_le .. 
  have tcap : (60*κ)*t≤n := Nat.le_trans (Nat.mul_le_mul_right t (by decide +kernel)) tpay
  have gap : 30*κ≤5*n := by
    have B := Nat.mul_le_mul_left 5 big
    exact Nat.le_trans (by decide +kernel) B
  have z : 2*Z+q≤2*n+2*t := by unfold Z;omega
  have c : (60*κ)*Z+(30*κ)*q≤(60*κ)*n+(60*κ)*t := by
    have normalize (a : Nat) : (30*κ)*(2*a)=(60*κ)*a := by ac_rfl
    calc
      _ = (30*κ)*(2*Z+q) := by rw [Nat.mul_add (30*κ) (2*Z) q,normalize]
      _ ≤ (30*κ)*(2*n+2*t) := Nat.mul_le_mul_left (30*κ) z
      _ = _ := by rw [Nat.mul_add (30*κ) (2*n) (2*t),normalize,normalize]
  have two : 2*((30*κ)*Z+12*n)≤2*((30*κ)*n) := by
    have e (m : Nat) : 2*((30*κ)*m)=(30*κ*2)*m := by ac_rfl
    rw [Nat.mul_add,e,e]
    have id : 30*κ*2=60*κ := by ac_rfl
    rw [id]
    omega
  unfold Layout.DonorLoad farHeight
  rw [←Nat.mul_assoc 10 3 κ]
  exact Nat.le_of_mul_le_mul_left two (by decide)

theorem actual_near_debit (n : Nat) :
    actualOldSlack n+n/2≤n ∧ Layout.DonorLoad n nearHeight (actualOldSlack n+n/2) := by
  refine ⟨initial_donor_room (Nat.le_refl _),?_⟩
  have p : 100*actualOldSlack n≤n := Nat.le_trans
    (Nat.mul_le_mul_right _ (by decide +kernel)) (show (100*κ)*actualOldSlack n≤n from Nat.mul_div_le ..)
  have t := Nat.mul_div_le n 2
  unfold Layout.DonorLoad nearHeight
  omega

theorem actual_core_width {n r : Nat} {σ : Rat} (sc : Scale n r σ) :
    0<width n r ∧ coreBudget n r≤width n r :=
  ⟨sc.wpos,sc.packed.bounds.1⟩

variable {g n e₀ : Nat} {F : Family g} {U : NormalLedger F n e₀}

theorem actual_far_debris_size (A : FarLayout U)
    (light : ∀ x,κ*load (sort_family U.regular) (binTop U) x+n≤2*(κ*n)) :
    ∀ x∈A.plan.exceptionActive,(A.plan.exceptionalFamily x).size≤actualFarK n := by
  intro x h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  have v := far_load_bound (light i)
  simpa [exceptionalFamily,activeHost,A.joined.edges] using v

theorem actual_near_debris_size (A : NearLayout U)
    (s : SortedInput (sort_family U.regular) n (binTop U)) :
    ∀ x∈A.plan.exceptionActive,(A.plan.exceptionalFamily x).size≤n := by
  intro x h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simpa [exceptionalFamily,activeHost,primary] using s.bounded (A.origins.first i)

theorem actual_small_panel {m p : Nat} {H : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {β : Rat} {qual : Fin (m+1)→Bool} (A : Layout G H D n R δ β p qual)
    {C : List (Fin (m+1+p))} (nd : C.Nodup) (sub : C⊆A.exceptionActive)
    (ps : (p:Rat)≤BlockClass.theta R*(n:Rat)) {k : Nat} (nk : n≤k) :
    (10^10+1)*A.panelOrder C≤k := by
  have width := actual_width A
  have card : C.length≤A.roster.debris.length := by
    simpa only [exceptionActive,List.length_map] using nd.length_le_of_subset sub
  have u : (10^10+1)*C.length≤n/2 := by
    have h : 2*(10^10+1)≤10^220 := by decide +kernel
    have z := Nat.le_trans (Nat.mul_le_mul h card)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) width)
    rw [Nat.mul_assoc] at z
    omega
  have v : (10^10+1)*p≤n/2 := by
    have h : ((2*(10^10+1):Nat):Rat)*BlockClass.theta R≤1 := by decide +kernel
    have b := Rat.mul_le_mul_of_nonneg_left ps (Rat.natCast_nonneg (a:=2*(10^10+1)))
    rw [←Rat.mul_assoc,←Rat.natCast_mul] at b
    have t := Rat.mul_le_mul_of_nonneg_right h (Rat.natCast_nonneg (a:=n))
    rw [Rat.one_mul] at t
    have cap := Rat.natCast_le_natCast.mp (Rat.le_trans b t)
    rw [Nat.mul_assoc] at cap
    omega
  have len : A.exceptionPassive.length=p := by simp [exceptionPassive]
  unfold panelOrder
  rw [List.length_append,len,Nat.mul_add]
  omega

end Paper
end BHPT.SmallCore.Regular
