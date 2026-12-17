module
public import BHPT.SmallCoreRegularRates

@[expose] public section

/-! From an unsorted flagged original list to simultaneous, paid regular
blocks. No bin ordering, occupancy, exclusion count, reserve or donor
condition occurs in the entry hypothesis. -/
namespace BHPT.SmallCore.Regular
variable {F : Family g} {J : Fin g→Bool} {o n m R κ T p : Nat} {δ β β' ε : Rat}

def sortedMarks (F : Family g) (J : Fin g→Bool) :=
  marked (fun i => J (sortOrigin F i))

def lastBin (o n : Nat) := 2*n-passive o n

theorem Ledger.original_ids (u : Ledger F J n T o ε) :
    (sortedMarks F J).length=(marked J).length ∧
    ∀ i,i∉sortedMarks F J→(sort_family F i).coreExcess≤T := by
  constructor
  · simpa [sortedMarks,marked] using (sort_flag_perm F J).length_eq
  · intro i h
    have ok : J (sortOrigin F i)=false := by
      simp [sortedMarks,marked] at h
      exact h
    exact u.core _ ok

theorem Ledger.input (u : Ledger F J n T o ε) (r : Rates R κ δ β β' ε)
    (large : orderBound R≤n) :
    lastBin o n+1+passive o n=2*n+1 ∧ SortedInput (sort_family F) n (lastBin o n) := by
  have room := r.passive_small u large
  have all : lastBin o n+1+passive o n=2*n+1 := by unfold lastBin;omega
  have eq := u.full
  rw [←all,Nat.add_mul] at eq
  have ceil := passive_bounds o n (r.setup large).npos
  exact ⟨all,sort_to_input F n _ u.bound (by omega)
    (by rw [Nat.succ_mul];omega) (by omega) u.short⟩

/-- The regime is decided on the original pre-exclusion load vector. -/
inductive Dispatched (G : Family g) (D : List (Fin g)) (n m R κ : Nat)
    (δ β β' : Rat) (p : Nat) : Type where
  | far (light : ∀ x,κ*load G m x+n≤2*(κ*n))
      (prepared : Far G D n m R δ β (gap κ) p)
  | near (large : ∃ x,2*(κ*n)<κ*load G m x+n)
      (prepared : Near G D n m R κ δ β' p)

theorem dispatch (u : Ledger F J n T o ε) (r : Rates R κ δ β β' ε)
    (large : orderBound R≤n) (stock : 4*T+1≤coreBudget n R) :
    Nonempty (Dispatched (sort_family F) (sortedMarks F J) n (lastBin o n) R κ
      δ β β' (passive o n)) := by
  classical
  obtain ⟨total,s⟩ := u.input r large
  obtain ⟨cnt,cap⟩ := u.original_ids
  by_cases near : ∃ x,2*(κ*n)<κ*load (sort_family F) (lastBin o n) x+n
  · obtain ⟨x,high⟩ := near
    obtain ⟨A⟩ := near_layout s _ cap stock (r.near_room u large total) r.k0
      (by rw [cnt];exact Nat.le_refl _) x high
    exact ⟨.near ⟨x,high⟩ A⟩
  · obtain ⟨A⟩ := far_layout s _ cap stock (r.far_room u large total)
      (Nat.le_of_eq cnt) (gap κ) r.step r.far
    exact ⟨.far (fun x => Nat.le_of_not_gt (fun h => near ⟨x,h⟩)) A⟩

theorem far_ceiling (u : 0<κ) (a : Nat) (low : κ*a+n≤2*(κ*n)) :
    (a:Rat)≤(2-gap κ)*(n:Rat) := by
  have k := Rat.natCast_pos.mpr u
  have h := Rat.natCast_le_natCast.mpr low
  push_cast at h
  have inv : gap κ*(κ:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt k)
  apply Rat.le_of_mul_le_mul_right _ k
  rw [Rat.mul_assoc (2-gap κ),Rat.mul_comm (n:Rat),← Rat.mul_assoc,show (2-gap κ)*(κ:Rat)=2*(κ:Rat)-1 by grind]
  grind

end BHPT.SmallCore.Regular
