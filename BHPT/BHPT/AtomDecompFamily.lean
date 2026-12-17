module
public import BHPT.AtomDecompBoundary
public import BHPT.AtomDecompPrices

@[expose] public section

namespace BHPT.AtomPrep.Decomp

variable {g K w l N : Nat} {F : Family g}

theorem series_restrict (f : Fin g→Nat) (m : Nat) (available : m≤Series f) :
    ∃ q : Fin g→Nat,(∀ i,q i≤f i) ∧ Series q=m := by
  induction g generalizing m with
  | zero =>
    rw [series_zero] at available
    exact ⟨f,fun _ => Nat.le_refl _,(series_zero f).trans (Nat.eq_zero_of_le_zero available).symm⟩
  | succ k ih =>
    rw [series_succ] at available
    let a := min m (f 0)
    obtain ⟨t,b,h⟩ := ih (fun i : Fin k => f i.succ) (m-a) (by dsimp [a]; omega)
    let q : Fin (k+1) → Nat := Fin.cases a t
    refine ⟨q,?_,?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact Nat.min_le_right _ _
      · intro j
        exact b j
    · rw [series_succ]
      change a+Series t=m
      rw [h]
      exact Nat.add_sub_of_le (Nat.min_le_left _ _)

theorem series_flat (g x : Nat) : Series (fun _ : Fin g => x)=g*x := by
  induction g with
  | zero => rw [series_zero,Nat.zero_mul]
  | succ g ih => rw [series_succ,ih,Nat.succ_mul,Nat.add_comm]

namespace Plan
variable {T : Tree} (P : Plan T K)

noncomputable def usableParents :=
  P.supply.filter fun p => decide (p∉P.topology.newOrder)

theorem available : T.leafParents ≤ P.usableParents.length+
    2*P.topology.skeleton.length+2*P.topology.newOrder.length := by
  have sub : P.supply⊆P.usableParents++P.topology.newOrder := by
    intro p m
    by_cases n : p∈P.topology.newOrder
    · exact List.mem_append_right _ n
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨m,decide_eq_true n⟩)
  have h := (show P.supply.Nodup from nd _).length_le_of_subset sub
  have q := P.stock
  rw [List.length_append] at h
  omega

def Regular (C : LeafCut P.topology) : Prop :=
  ∀ x∈C.leaves,C.parent x∉P.topology.skeleton ∧ C.parent x∉P.topology.newOrder

theorem select (q : Nat) (h : q≤P.usableParents.length) :
    ∃ C : LeafCut P.topology, P.Regular C ∧ C.leaves.length=q := by
  let R := P.usableParents.take q
  have d : R.Nodup := ((show P.supply.Nodup from nd _).filter _).take
  have sub : R⊆P.supply := fun _ m => (List.mem_filter.mp (List.mem_of_mem_take m)).1
  refine ⟨P.harvest d sub,?_,?_⟩
  · intro x hx
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
    have n := P.tip_good (sub m)
    have u : p∈P.usableParents := List.mem_of_mem_take m
    change P.tipParent (P.tip p)∉_ ∧ P.tipParent (P.tip p)∉_
    rw [P.tipParent_eq n]
    exact ⟨n.1,of_decide_eq_true (List.mem_filter.mp u).2⟩
  · change (R.map P.tip).length=q
    rw [List.length_map,List.length_take,Nat.min_eq_left h]

end Plan

structure Stage (F : Family g) (K w l N : Nat) where
  plans : (i : Fin g)→Plan (F i) K
  priced : ∀ i,(plans i).Priced w N l

namespace Stage

/-- One and the same explicit cutoff is used simultaneously for every
original guest; roots are fixed before choosing dyadic thresholds. -/
theorem exists_stage (F : Family g) (K w l N : Nat) (wpos : 0<w) (lpos : 0<l)
    (capacity : minAtomSize w l≤K) (big : anchorCutoff w K≤N)
    (fits : ∀ i,(F i).order≤N) : Nonempty (Stage F K w l N) := by
  have each := fun i => Plan.priced_plan (F i) ⟨0,(F i).nonempty⟩ K w N l
    wpos lpos capacity big (fits i)
  exact ⟨⟨fun i => Classical.choose (each i),fun i => (Classical.choose_spec (each i)).2⟩⟩

variable (S : Stage F K w l N)

abbrev Crops := (i : Fin g) → LeafCut (S.plans i).topology

noncomputable def result (C : S.Crops) : AtomDecomposition F K := fun i => (C i).result

theorem sound (C : S.Crops) : (S.result C).Sound := fun i => (C i).sound

theorem meetings (C : S.Crops) : ∀ i,(S.result C i).MeetingOlder :=
  fun i => (C i).meetings (S.plans i).meeting_older

theorem caps (C : S.Crops) : (S.result C).NonhubCap (topCut w K N) :=
  (S.result C).cap_of_cuts S.plans _ (fun i => (S.priced i).upper) (fun _ => rfl)

theorem pinned (C : S.Crops) (i) {p} (m : p∈(S.result C i).hubs) :
    baseCut w K N≤2*((S.result C i).pins p).length := (S.priced i).hubPins p m

theorem small_hubs (C : S.Crops) (i) : (S.result C i).hubs.length≤hubQuota w K N :=
  (S.priced i).hubCount

theorem free_degree (C : S.Crops) (i) {A} (a : A∈(S.result C i).atoms) {x} (u : x∈A.free) :
    (F i).graph.degree x≤(S.plans i).lowCut := by
  obtain ⟨B,m,d,rfl⟩ := (C i).origin a
  exact (S.plans i).free_degree m (((C i).mem_remaining _).mp u).1

theorem guest_expenses (C : S.Crops) (i) :
    16*w*(K*(S.result C i).exceptionalCharge)≤N ∧
    8*w*((S.plans i).lowCut*(S.result C i).newOrder.length)≤N ∧
    4*w*((S.plans i).lowCut*(S.result C i).linkCount)≤N :=
  ⟨(S.priced i).exceptional,(S.priced i).newWeighted,(S.priced i).linksWeighted⟩

noncomputable def capacity (i : Fin g) := (S.plans i).usableParents.length

theorem expense (i : Fin g) :
    4*w*(F i).leafParents ≤ 4*w*S.capacity i+N := by
  have h := Nat.mul_le_mul_left (4*w) (S.plans i).available
  rw [Nat.add_assoc,Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add_left (S.priced i).excludedTips _)

theorem family_stock : 4*w*leafStock F ≤ 4*w*Series S.capacity + g*N := by
  have x := series_le (fun i => 4*w*(F i).leafParents) (fun i => 4*w*S.capacity i+N)
    (fun i => S.expense i)
  rw [series_mul,series_add,series_mul,series_flat] at x
  exact x

def Regular (C : S.Crops) : Prop := ∀ i,(S.plans i).Regular (C i)

theorem parent_kind (C : S.Crops) (reg : S.Regular C) (i) {x} (m : x∈(S.result C i).terminal) :
    (∃ h∈(S.result C i).hubs,(S.result C i).parent x∈(S.result C i).pins h) ∨
    (∃ A∈(S.result C i).atoms,(S.result C i).parent x∈A.free) := by
  obtain ⟨s,n⟩ := reg i x m
  by_cases a : (S.result C i).parent x∈(S.result C i).anchors
  · rcases List.mem_append.mp a with old|new
    · rcases List.mem_append.mp old with sk|pin
      · exact False.elim (s sk)
      · exact .inl (List.mem_flatMap.mp pin)
    · exact False.elim (n new)
  · exact .inr (((S.sound C i).freeCover _).mpr ⟨a,(S.sound C i).parentActive x m⟩)

theorem take_each (q : Fin g→Nat) (enough : ∀ i,q i≤S.capacity i) :
    ∃ C : S.Crops,S.Regular C ∧ ∀ i,(S.result C i).terminal.length=q i := by
  have c (i : Fin g) := (S.plans i).select (q i) (enough i)
  exact ⟨fun i => Classical.choose (c i),fun i => (Classical.choose_spec (c i)).1,
    fun i => (Classical.choose_spec (c i)).2⟩

theorem take_total (m : Nat) (enough : m≤Series S.capacity) :
    ∃ C : S.Crops, S.Regular C ∧ Series (fun i => (S.result C i).terminal.length)=m := by
  obtain ⟨q,b,n⟩ := series_restrict S.capacity m enough
  obtain ⟨C,k,h⟩ := S.take_each q b
  refine ⟨C,k,?_⟩
  exact (congrArg Series (funext h)).trans n

theorem crop_total (wpos : 0<w) (m : Nat) (room : 4*w*m+g*N≤4*w*leafStock F) :
    ∃ C : S.Crops, S.Regular C ∧ Series (fun i => (S.result C i).terminal.length)=m :=
  S.take_total m (Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (Nat.le_trans room S.family_stock)) (Nat.mul_pos (by decide) wpos))

end Stage
end BHPT.AtomPrep.Decomp
