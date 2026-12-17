module
public import BHPT.TerminalMarkBank
public import BHPT.AtomDecompAYdir

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinColor TerminalMoments Decomp
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)

def guestParents (D : AtomDecomposition F K) (i : Fin g) : List D.LeafID :=
  (List.finRange D.idList.length).filter (fun u => decide (D.treeOf u=i))

theorem guest_parents_mem (D : AtomDecomposition F K) (i : Fin g) (u : D.LeafID) :
    u∈guestParents D i ↔ D.treeOf u=i := by simp [guestParents]

include J in
theorem guest_parents_cap (i : Fin g) : (guestParents D i).length≤v := by
  let L := (guestParents D i).map D.leafAt
  have nd : L.Nodup :=
    nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
      (fun {_ _} _ _ e => get_inj D.idList_distinct e)
  have small : L.length≤(D.idList.filter (fun x => decide (x.1=i))).length := by
    apply List.Nodup.length_le_of_subset nd
    intro x m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨List.get_mem _ _,decide_eq_true ((guest_parents_mem D i u).mp hu)⟩
  change (guestParents D i).length≤v
  have p : (D.pending i).length≤(F i).order := by
    unfold AtomDecomposition.pending
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_finRange))
  rw [List.length_map,(D.row_exact i).length_eq,List.length_map] at small
  have s := J.size i
  have o := J.order
  exact Nat.le_trans small (Nat.le_trans p (by omega))

/-- A deterministic guest charge from the exact original terminal IDs.
The predicate can select ordinary owners only, or all terminal parents. -/
noncomputable def parentCensus (S : D.LeafID→Bool) (f : D.LeafID→Rat)
    (y : Fin v) (i : Fin g) : Rat :=
  (((guestParents D i).filter S).map fun u => (J.plan.law u).first y*f u/(v:Rat)).sum

theorem parent_census_cap (S : D.LeafID→Bool) (f : D.LeafID→Rat)
    (bound : ∀ u,Box (f u) 1) (y : Fin v) (i : Fin g) :
    Box (J.parentCensus S f y i) 2 := by
  let L := (guestParents D i).filter S
  let s := (v:Rat)⁻¹
  have v0 : 0<(v:Rat) := Rat.natCast_pos.mpr J.v0
  have s0 : 0≤s := Rat.le_of_lt (Rat.inv_pos.mpr v0)
  have b (u) : Box ((J.plan.law u).first y*f u/(v:Rat)) (2*s) := by
    have h := (J.valid.profile u).left y
    have first : Box ((J.plan.law u).first y) 2 :=
      ⟨by have t := J.b0; have a := h.1; have c := J.m1; grind,by have t := J.b0; have a := h.2; grind⟩
    have second : Box s s := ⟨by grind,Rat.le_refl⟩
    simpa only [Rat.mul_one,Rat.div_def] using (first.mul (bound u)).mul second
  have w := sum_box L _ (fun _ => 2*s) (fun u _ => b u)
  rw [rat_sum_const] at w
  have len : L.length≤v := Nat.le_trans (List.length_filter_le ..) (J.guest_parents_cap i)
  have m0 : (0:Rat)≤2 := by decide
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) (Rat.mul_nonneg m0 s0)
  have e : (v:Rat)*(2*s)=2 := by
    have n := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
    change (v:Rat)*(2*(v:Rat)⁻¹)=2
    grind
  rw [e] at q
  exact w.weaken q

/-- For the particular same-draw column, ordinary parent weights sum
over original terminal IDs whose payer is a non-pin coordinate. -/
def ordinaryOwner (u : D.LeafID) : Bool := match J.route.owner u with
  | .inl _ => false
  | .inr _ => true

noncomputable def ordinaryMarkedWeight (f : D.LeafID→Rat) (y : Fin v)
    (stock : Fin g→Rat) (i : Fin g) : Rat :=
  J.parentCensus J.ordinaryOwner f y i*(stock i)⁻¹*(v:Rat)⁻¹

theorem ordinary_marked_weight_cap (f : D.LeafID→Rat) (y : Fin v)
    (stock : Fin g→Rat) (a : Rat) (a0 : 0<a) (floor : ∀ i,a≤stock i)
    (bounded : ∀ u,Box (f u) 1) (i : Fin g) :
    Box (J.ordinaryMarkedWeight f y stock i) ((2*a⁻¹)*(v:Rat)⁻¹) := by
  have b := J.parent_census_cap J.ordinaryOwner f bounded y i
  have vs := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have ss : 0<stock i := by have h := floor i; grind
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have inv' := Rat.le_of_lt (Rat.inv_pos.mpr ss)
  have le : (stock i)⁻¹≤a⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ ss
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt ss)]
    have h := Rat.mul_le_mul_of_nonneg_left (floor i) inv
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt a0)] at h
  have dist : Box (stock i)⁻¹ a⁻¹ := ⟨by grind,le⟩
  exact (b.mul dist).mul ⟨by grind,Rat.le_refl⟩

noncomputable def ordinaryMarkedColumn {c : Nat} (P : BulkPaint v g c)
    (y z : Fin v) (away : z≠y) (ink : Fin c) (f : D.LeafID→Rat)
    (a : Rat) (a0 : 0<a)
    (floor : ∀ i,a≤(P.stock (guestSlotPort i y)).wanted ink)
    (bounded : ∀ u,Box (f u) 1) :
    MarkedSlotColumn v g c where
  origin := y
  target := z
  off := away
  ink := ink
  weight := J.ordinaryMarkedWeight f y (fun i => (P.stock (guestSlotPort i y)).wanted ink)
  cap := (2*a⁻¹)*(v:Rat)⁻¹
  bounded := J.ordinary_marked_weight_cap f y _ a a0 floor bounded

theorem ordinary_weight_recovers (f : D.LeafID→Rat) (y : Fin v)
    (stock : Fin g→Rat) (floor : ∀ i,0<stock i) (i : Fin g) (p : Rat) :
    J.ordinaryMarkedWeight f y stock i*(stock i*p)=
      J.parentCensus J.ordinaryOwner f y i*p*(v:Rat)⁻¹ := by
  have eq := Rat.inv_mul_cancel (stock i) (Rat.ne_of_gt (floor i))
  unfold ordinaryMarkedWeight
  grind

/-- The guest coefficients sum to the original parent goal, not
to a surrogate graph census. This is valid for signed coefficients;
select ordinary owners and add the complementary pin goal separately. -/
theorem parent_census_goal (S : D.LeafID→Bool) (f : D.LeafID→Rat)
    (y : Fin v) (b : Fin g→Rat) :
    ((List.finRange g).map fun i => J.parentCensus S f y i*b i).sum =
      J.goal (column (D:=D) y (fun u => if S u then f u else 0) b) := by
  rw [J.column_goal]
  let U := List.finRange D.idList.length
  let w := fun u : D.LeafID => (J.plan.law u).first y*f u/(v:Rat)
  have ev (i : Fin g) :
      J.parentCensus S f y i*b i =
        (U.map fun u => if D.treeOf u=i ∧ S u=true then w u*b i else 0).sum := by
    unfold parentCensus guestParents
    change (((U.filter (fun u => decide (D.treeOf u=i))).filter S).map w).sum*b i=_
    rw [Rat.mul_comm,←rat_sum_map_scale,List.filter_filter,
      sum_filter_as_ite U _ (fun u => b i*w u)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : D.treeOf u=i <;> cases S u <;> simp [h,Rat.mul_comm]
  rw [List.map_congr_left (fun i _ => ev i)]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  have uniq : ((List.finRange g).filter (fun i => decide (D.treeOf u=i))).Perm [D.treeOf u] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro i
    simp [Eq.comm]
  by_cases a : S u=true
  · simp only [a,and_true,ite_true]
    have eq := sum_filter_as_ite (List.finRange g) (fun i => decide (D.treeOf u=i))
      (fun i => w u*b i)
    simp only [decide_eq_true_eq] at eq
    rw [←eq,rat_sum_perm uniq]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    dsimp [w]
    simp only [Rat.div_def]
    grind
  · simp [a,rat_sum_const,Rat.mul_zero,Rat.zero_mul,Rat.div_def]

theorem ordinary_marked_column_mean {c : Nat} (P : BulkPaint v g c)
    (y z : Fin v) (away : z≠y) (ink : Fin c) (f : D.LeafID→Rat)
    (a : Rat) (a0 : 0<a) (floor : ∀ i,a≤(P.stock (guestSlotPort i y)).wanted ink)
    (bounded : ∀ u,Box (f u) 1) (pA pB : Rat) (kp : P.keepRate=shoreKeep pA pB)
    (pv : ∀ i,(P.stock (guestSlotPort i y)).protMass=1-shoreKeep pA pB (guestSlotPort i y))
    (iv : ∀ i,(P.stock (guestSlotPort i y)).idealVacant=
      nativeDyadicVacancyShore P.bank P.rounds pA pB (guestSlotPort i y)) :
    let C := J.ordinaryMarkedColumn P y z away ink f a a0 floor bounded
    expectation P.keepRate (allNativePorts v g) (scoreOf (C.outer P)) =
      J.goal (column (D:=D) y (fun u => if J.ordinaryOwner u then f u else 0)
        (fun _ => 1-pB))/(v:Rat) := by
  intro C
  let S := fun i : Fin g => P.stock (guestSlotPort i y)
  let w := J.ordinaryMarkedWeight f y (fun i => (S i).wanted ink)
  have outerValue : scoreOf (C.outer P) = fun k =>
      ((List.finRange g).map fun i => w i*(nativeColorForecast P.bank P.rounds (guestSlotPort i y)
        (S i) ink k*indicator (!(k (guestSlotPort i z))))).sum := by
    funext k
    unfold scoreOf MarkedSlotColumn.outer
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (if k (guestSlotPort i z) then 0 else
      w i*nativeColorForecast P.bank P.rounds (guestSlotPort i y) (S i) ink k)=_
    cases k (guestSlotPort i z) <;> simp [indicator,Rat.mul_one,Rat.mul_zero]
  rw [kp,outerValue,normal_slot_protected_census P.bank P.rounds pA pB y z away S ink w pv iv,
    ←J.parent_census_goal J.ordinaryOwner f y (fun _ => 1-pB)]
  rw [Rat.div_def,Rat.mul_comm _ (v:Rat)⁻¹,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have h : ∀ j,0<(S j).wanted ink := fun j => by
    have e := floor j
    change a≤(S j).wanted ink at e
    grind
  rw [J.ordinary_weight_recovers f y _ h i]
  exact Rat.mul_comm _ _

end BHPT.AtomPrep.AtomDecomposition.TipBook
