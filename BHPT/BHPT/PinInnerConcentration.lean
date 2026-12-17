module
public import BHPT.AtomOuterSimultaneous
public import BHPT.PinDyadicProtected

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {l r m : Nat}

theorem possible_clash_symmetric {lines : Fin m→Line l r} {x y : Fin m}
    (h : possibleClash lines x y) : possibleClash lines y x :=
  ⟨h.1.symm,h.2.elim (fun e => .inl e.symm) (fun e => .inr e.symm)⟩

def copyPortList (lines : Fin m→Line l r) (p : Port l r) : List (Fin m) :=
  (List.finRange m).filter fun x => decide (touch p (lines x))

theorem copy_port_list_length (lines : Fin m→Line l r) (p : Port l r) :
    (copyPortList lines p).length=degree ((List.finRange m).map lines) p := by
  simp only [copyPortList,degree,List.filter_map,List.length_map,Function.comp_def]

def copyNeighborList (lines : Fin m→Line l r) (x : Fin m) : List (Fin m) :=
  copyPortList lines (left (lines x))++copyPortList lines (right (lines x))

theorem copy_neighbor_covers {lines : Fin m→Line l r} {x y : Fin m}
    (h : possibleClash lines x y) : y∈copyNeighborList lines x := by
  rcases h.2 with E|E
  · exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true (Or.inl (congrArg Sum.inl E))⟩)
  · exact List.mem_append_right _ (List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true (Or.inr (congrArg Sum.inr E))⟩)

theorem copy_neighbor_length (lines : Fin m→Line l r) (q : Nat)
    (cap : ∀ p,degree ((List.finRange m).map lines) p≤q) (x : Fin m) :
    (copyNeighborList lines x).length≤2*q := by
  simp only [copyNeighborList,List.length_append,copy_port_list_length]
  have L := cap (left (lines x))
  have R := cap (right (lines x))
  omega

def planKeyFiber (n : Nat) (x : Fin m) : List (PlanAddress m) :=
  (planAddresses m n).filter (fun a => decide (labelKey a=x))

private theorem root_key_fiber_two (x : Fin m) :
    (((mergeAddresses m).map rootKey).filter (fun a => decide (labelKey a=x))).length≤2 := by
  rw [List.filter_map,List.length_map]
  have h : _ ≤ ([Sum.inl x,Sum.inr x] : List (MergeAddress m)).length :=
    List.Nodup.length_le_of_subset
      ((merge_addresses_nodup m).filter ((fun a => decide (labelKey a=x)) ∘ rootKey)) (by
        intro a ha
        have z := of_decide_eq_true (List.mem_filter.mp ha).2
        cases a with
        | inl y =>
          change y=x at z
          subst y
          exact List.mem_cons_self ..
        | inr y =>
          change y=x at z
          subst y
          simp)
  exact h

theorem plan_key_fiber_bound (n : Nat) (x : Fin m) :
    (planKeyFiber n x).length+2≤2*2^n := by
  induction n with
  | zero => simp [planKeyFiber,planAddresses]
  | succ n ih =>
    have b := root_key_fiber_two x
    have e (c : Bool) :
        (((planAddresses m n).map (prependKey c)).filter (fun a => decide (labelKey a=x))).length=
          (planKeyFiber n x).length := by
      simp only [List.filter_map,List.length_map,Function.comp_def]
      rfl
    rw [planKeyFiber,planAddresses,List.filter_append,List.filter_append,List.length_append,
      List.length_append,e,e,Nat.pow_succ]
    omega

def copyConeBudget (q n d : Nat) : Nat := (2*q+1)^(n*(d+1))

theorem copy_cone_card {lines : Fin m→Line l r} (q s : Nat)
    (cap : ∀ p,degree ((List.finRange m).map lines) p≤q)
    (L : List (Fin m)) (nd : L.Nodup) (x : Fin m)
    (all : ∀ y∈L,Within (possibleClash lines) s x y) :
    L.length≤(2*q+1)^s := by
  apply Nat.le_trans (nd.length_le_of_subset ?_) (walk_ball_length (copyNeighborList lines)
    (2*q) (copy_neighbor_length lines q cap) s x)
  exact fun y h => within_walk_ball _ copy_neighbor_covers _ _ _ (all y h)

/-- Even conditioning on the whole initial coloring, a copy reads
only coins indexed within its literal conflict neighborhood. Each
copy index occurs twice at each internal dyadic node. -/
theorem actual_plan_read_card {lines : Fin m→Line l r} (q n d : Nat)
    (cap : ∀ p,degree ((List.finRange m).map lines) p≤q) (x : Fin m) :
    (planReadSet lines n d x).length≤copyConeBudget q n d*(2*2^n) := by
  let B := walkBall (copyNeighborList lines) (n*(d+1)) x
  have nd : (planReadSet lines n d x).Nodup := (plan_addresses_nodup m n).filter _
  have sub : planReadSet lines n d x ⊆ B.flatMap (planKeyFiber n) := by
    intro a ha
    have h := plan_read_mem.mp ha
    exact List.mem_flatMap.mpr ⟨labelKey a,within_walk_ball _ copy_neighbor_covers _ _ _ h.2,
      List.mem_filter.mpr ⟨h.1,decide_eq_true rfl⟩⟩
  have s := flatMap_length_bound B (planKeyFiber n) (2*2^n)
    (fun y _ => Nat.le_trans (Nat.le_add_right _ _) (plan_key_fiber_bound n y))
  exact Nat.le_trans (nd.length_le_of_subset sub)
    (Nat.le_trans s (Nat.mul_le_mul_right _ (walk_ball_length _ _ (copy_neighbor_length lines q cap) _ _)))

/-- Reverse read incidence: a fixed primitive coin can only affect
copy indices in the same conflict ball around its own index. -/
theorem actual_plan_reverse_card {lines : Fin m→Line l r} (q n d : Nat)
    (cap : ∀ p,degree ((List.finRange m).map lines) p≤q)
    (L : List (Fin m)) (nd : L.Nodup) (a : PlanAddress m) (active : Fin m→Bool)
    (read : ∀ x∈L,active x=true→a∈planReadSet lines n d x) :
    (L.filter active).length≤copyConeBudget q n d := by
  apply copy_cone_card q _ cap _ (nd.filter _) (labelKey a)
  intro y hy
  exact radius_reverse possible_clash_symmetric
    (plan_read_mem.mp (read y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2)).2

noncomputable def selectedCopyScore {lines : Fin m→Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (w : Fin m→Rat)
    (C : Rat) (C0 : 0≤C) (cap : ∀ x,Box (w x) C) (x : Fin m) :
    RangedRead (PlanAddress m) where
  width := C
  width_nonneg := C0
  addresses := planReadSet lines n d x
  eval ω := w x*underPlan P d x ω
  reads ω σ agree := congrArg (fun t => w x*t) (plan_selection_reads P d x ω σ agree)
  range ω σ := by
    unfold underPlan
    cases h : (executePlan P (readPlan ω) d).mask x <;>
      cases h' : (executePlan P (readPlan σ) d).mask x <;>
      simp only [indicator,ite_false,ite_true,Bool.false_eq_true,Rat.mul_zero,Rat.mul_one]
    · simpa only [Rat.zero_add] using C0
    · have h₁ := (cap x).1
      grind
    · simpa only [Rat.zero_add] using (cap x).2
    · grind

noncomputable def selectedCopyFamily {lines : Fin m→Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (w : Fin m→Rat)
    (C : Rat) (C0 : 0≤C) (cap : ∀ x,Box (w x) C) (L : List (Fin m)) :
    List (RangedRead (PlanAddress m)) :=
  L.map (selectedCopyScore P d w C C0 cap)

theorem selected_copy_score_value {lines : Fin m→Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d : Nat) (w : Fin m→Rat)
    (C : Rat) (C0 : 0≤C) (cap : ∀ x,Box (w x) C) (L : List (Fin m)) (ω : PlanAddress m→Bool) :
    scoreOf (selectedCopyFamily P d w C C0 cap L) ω=
      (L.map (fun x => w x*underPlan P d x ω)).sum := by
  unfold scoreOf selectedCopyFamily
  rw [List.map_map]
  rfl

theorem selected_copy_family_credit {lines : Fin m→Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (d q : Nat) (stock : ∀ p,degree ((List.finRange m).map lines) p≤q)
    (w : Fin m→Rat) (C : Rat) (C0 : 0≤C) (cap : ∀ x,Box (w x) C)
    (L : List (Fin m)) (nd : L.Nodup) :
    (∀ a,addressWidth (selectedCopyFamily P d w C C0 cap L) a≤(copyConeBudget q n d:Rat)*C) ∧
    rangeTotal (planAddresses m n) (selectedCopyFamily P d w C C0 cap L)≤
      ((L.length*(copyConeBudget q n d*(2*2^n)):Nat):Rat)*C := by
  letI : BEq (PlanAddress m) := instBEqOfDecidableEq
  constructor
  · intro a
    unfold addressWidth selectedCopyFamily
    rw [List.map_map]
    simp only [Function.comp_def,selectedCopyScore]
    change (L.map (fun x => if a∈planReadSet lines n d x then C else 0)).sum≤_
    rw [show (fun x => if a∈planReadSet lines n d x then C else 0)=
        fun x => if decide (a∈planReadSet lines n d x) then C else 0 from
      funext (fun _ => by simp only [decide_eq_true_eq]),←sum_filter_as_ite,rat_sum_const]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (actual_plan_reverse_card q n d stock L nd a _ (fun _ _ e => of_decide_eq_true e))) C0
  · unfold rangeTotal selectedCopyFamily
    rw [List.map_map]
    simp only [Function.comp_def,selectedCopyScore]
    let A := planAddresses m n
    let R := copyConeBudget q n d*(2*2^n)
    change (L.map (fun x => (((A.filter fun a => decide (a∈planReadSet lines n d x)).length:Nat):Rat)*C)).sum≤_
    have z (x : Fin m) (hx : x∈L) :
        (((A.filter fun a => decide (a∈planReadSet lines n d x)).length:Nat):Rat)*C≤(R:Rat)*C := by
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
        (Nat.le_trans (List.Nodup.length_le_of_subset ((plan_addresses_nodup m n).filter _)
          (fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2))
          (actual_plan_read_card q n d stock x))) C0
    have F := rat_sum_map_le L _ _ z
    rw [rat_sum_const] at F
    rw [Rat.natCast_mul,Rat.mul_assoc]
    exact F

/-- A protected color plan has exactly the promised port cap, for
its actual indexed copy list, hence both credit bounds apply in
every protection fiber and for every deterministic proper coloring. -/
theorem protected_plan_degree {n : Nat} {E : List (Line l r)} {w : Line l r→Rat}
    (P : ProtectedPlan n E w) (positive : ∀ e∈E,0≤w e)
    (cap : ∀ p,(E.map (fun e => if touch p e then w e else 0)).sum≤1) :
    ∀ p,degree ((List.finRange P.colored.length).map (fun x => (P.colored[x.val]).1)) p≤2^n := by
  intro p
  have E' : (List.finRange P.colored.length).map (fun x => (P.colored[x.val]).1)=P.colored.map Prod.fst := by
    apply List.ext_getElem
    · simp
    · intro i a b
      simp
  rw [E',P.exact_copies]
  exact rounded_capacity _ _ _ positive cap p

end BHPT.AtomPrep.PinMerge
