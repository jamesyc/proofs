module
public import BHPT.SmallCoreRegularRemoval

@[expose] public section

/-! Variable-linear §5 and Aggregate-core §1.1, far roster. Only
unexcluded bin labels are passed through the regular-block machinery. -/
namespace BHPT.SmallCore.Regular
variable {F : Family g} {n m R T : Nat} {δ β : Rat}

theorem half {n a : Nat} (h : n≤2*a) : (n:Rat)/2≤(a:Rat) := by
  have h' := Rat.natCast_le_natCast.mpr h
  push_cast at h'
  grind

theorem Merged.accepted (M : Merged F (slot F m)) (s : SortedInput F n m)
    (D : List (Fin g)) (cap : ∀ i,i∉D→(F i).coreExcess≤T) (stock : 4*T+1≤coreBudget n R) :
    Accepted M.family n R (kept F m D) := by
  constructor
  · intro x _
    apply half
    rw [M.edges]
    exact (s.band x).1
  · intro x _
    rw [M.edges]
    exact (s.band x).2
  · intro x h
    exact Nat.le_trans (M.bin_core s x T
      (fun i e => cap i ((kept_iff _ _ _ x).mp h i e))) stock

theorem Scale.precision_n (q : Scale n R δ) : 1≤BlockClass.precision R*(n:Rat) := by
  have weight := BlockClass.precision_pos q.Rpos
  have ord := q.enough
  have rr := q.many
  have prev := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (show R≤n by omega)) (Rat.le_of_lt weight)
  have exact' : BlockClass.precision R*(R:Rat)=1 := by
    unfold BlockClass.precision
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr q.Rpos))
  rw [exact'] at prev
  exact prev

structure Far (F : Family g) (D : List (Fin g)) (n m R : Nat) (δ β η : Rat) (p : Nat) where
  joined : Merged F (slot F m)
  plan : Layout joined.family F D n R δ β p (light joined.family n η)
  donors : ∀ i∈plan.chosen.donors.flatten, (load F m i:Rat)≤(1+η/4)*(n:Rat)

theorem far_layout (s : SortedInput F n m) (D : List (Fin g))
    (cap : ∀ i,i∉D→(F i).coreExcess≤T) (stock : 4*T+1≤coreBudget n R)
    {p d : Nat} (r : Room n m R δ β p d) (loss : D.length≤d)
    (η : Rat) (step : BlockClass.precision R≤η/32) (rate : 2*(1+η/8)*β≤η/16) :
    Nonempty (Far F D n m R δ β η p) := by
  obtain ⟨M⟩ := merge F (slot F m)
  obtain ⟨A⟩ := prepare r.scale M.family (kept F m D) ((List.nodup_finRange _).filter _)
    (M.accepted s D cap stock)
  obtain ⟨many,pair⟩ := r.supply F D loss
  have count := label_count F m D
  have raw : (((kept F m D).map (fun i => (M.family i).size)).sum) ≤
      ((kept F m D).length+((excluded F m D).length+1))*n := by
    rw [←Nat.add_assoc,count]
    exact M.restricted_budget s _
  have n0 := Rat.natCast_pos.mpr r.scale.npos
  have t0 := Rat.mul_pos (BlockClass.theta_pos r.scale.Rpos) n0
  have a := BlockClass.precision_pos r.scale.Rpos
  have b := r.thin
  have z := BlockClass.theta_pos r.scale.Rpos
  have e : 0≤η := by grind
  have tiny : β≤η/32 := by
    have b0 : 0≤β := by grind
    have y := Rat.mul_le_mul_of_nonneg_right (show 2≤2*(1+η/8) by grind) b0
    grind
  have extra : (((excluded F m D).length+1:Nat):Rat)≤η/16*(n:Rat) := by
    have x := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
    have y := Rat.mul_le_mul_of_nonneg_right step (Rat.le_of_lt n0)
    have o := r.scale.precision_n
    have pz : 0≤(p:Rat) := Rat.natCast_nonneg
    push_cast at pair ⊢
    grind
  obtain ⟨c,u,f,l⟩ := A.far r.scale η β (by grind) r.thin rate many _ extra raw _ pair
  obtain ⟨bank⟩ := c.bank r.thin
  refine ⟨⟨M,⟨A,c,bank,u,f⟩,?_⟩⟩
  intro i im
  have y := l i im
  rw [M.edges] at y
  exact y

end BHPT.SmallCore.Regular
