module
public import BHPT.PathCaseP3MarkReads

@[expose] public section

/-! Mixed P3 reads charge at most one marked term per coordinate;
the ordinary read budget is retained rather than duplicated. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g : Nat}

theorem mark_addresses_length (W : List (RawAddress v g×Bool)) :
    (markAddresses W).length≤2*W.length := by
  induction W with
  | nil => simp [markAddresses]
  | cons a W ih =>
    change ((fibers a.1) ++ markAddresses W).length≤2*(a::W).length
    have h : (fibers a.1).length≤2 := by
      cases a with
      | mk z b => cases z <;> simp [fibers]
    simp only [List.length_append,List.length_cons]
    omega

theorem column_mark_unique (Z : List (Fin v)) (a : Address v g) {i j : Fin g}
    (hi : a∈markAddresses (columnMark i Z)) (hj : a∈markAddresses (columnMark j Z)) : i=j := by
  have r {k : Fin g} (h : a∈markAddresses (columnMark k Z)) :
      ∃ z,base a=(.inr (k,z):RawAddress v g) := by
    obtain ⟨t,ht,w⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨z,fiber_of_member.mp w⟩
  obtain ⟨u,hu⟩ := r hi
  obtain ⟨z,hz⟩ := r hj
  exact congrArg Prod.fst (Sum.inr.inj (hu.symm.trans hz))

private theorem marked_filter_one {ι : Type} (I : List ι) (nd : I.Nodup)
    (W : ι→List (RawAddress v g×Bool)) (a : Address v g)
    (once : ∀ i∈I,∀ j∈I,a∈markAddresses (W i)→a∈markAddresses (W j)→i=j) :
    (I.filter fun i=>decide (a∈markAddresses (W i))).length≤1 := by
  let T := I.filter (fun i=>decide (a∈markAddresses (W i)))
  change T.length≤1
  have d := nd.filter (fun i=>decide (a∈markAddresses (W i)))
  have m (i : ι) (hi : i∈T) : i∈I ∧ a∈markAddresses (W i) := by
    simpa [T] using hi
  cases h : T with
  | nil => simp
  | cons i J =>
    have hI : i∈T := by simp [h]
    have sub : T ⊆ [i] := by
      intro j hj
      exact List.mem_singleton.mpr (once j (m j hj).1 i (m i hI).1 (m j hj).2 (m i hI).2)
    have f := List.Nodup.length_le_of_subset d sub
    change T.length≤1 at f
    simpa only [h] using f

theorem mark_point_budget {ι : Type} (I : List ι) (nd : I.Nodup)
    (R : ι→RangedRead (NativePort v g)) (W : ι→List (RawAddress v g×Bool))
    (zero : ∀ i ω,Box ((R i).eval ω) (R i).width)
    (a : Address v g) (cap D : Rat) (cap0 : 0≤cap)
    (hcap : ∀ i∈I,(R i).width≤cap) (native : nativeWidth (I.map R) a≤D)
    (once : ∀ i∈I,∀ j∈I,a∈markAddresses (W i)→a∈markAddresses (W j)→i=j) :
    addressWidth (I.map fun i=>markRead (R i) (W i) (zero i)) a≤D+cap := by
  apply Rat.le_trans (width_sum_bound I R W zero a cap hcap)
  apply rat_add_le native
  have h := Rat.natCast_le_natCast.mpr (marked_filter_one I nd W a once)
  simpa using Rat.mul_le_mul_of_nonneg_right h cap0

theorem mark_total_budget {ι : Type} (I : List ι) (U : List (Address v g)) (nd : U.Nodup)
    (R : ι→RangedRead (NativePort v g)) (W : ι→List (RawAddress v g×Bool))
    (zero : ∀ i ω,Box ((R i).eval ω) (R i).width)
    (cap : Rat) (cap0 : 0≤cap) (hcap : ∀ i∈I,(R i).width≤cap) (k : Nat)
    (few : ∀ i∈I,(W i).length≤k) :
    rangeTotal U (I.map fun i=>markRead (R i) (W i) (zero i)) ≤
      (U.map (nativeWidth (I.map R))).sum + (I.length:Rat)*((2*k:Nat):Rat)*cap := by
  rw [←exact_width_double_count]
  let charge (a : Address v g) := ((I.filter fun i=>decide (a∈markAddresses (W i))).length:Rat)*cap
  have h (a : Address v g) : addressWidth (I.map fun i=>markRead (R i) (W i) (zero i)) a≤
      nativeWidth (I.map R) a+charge a := width_sum_bound I R W zero a cap hcap
  apply Rat.le_trans (rat_sum_map_le U _ _ fun a _=>h a)
  rw [rat_sum_map_add]
  apply rat_add_le Rat.le_refl
  have e (a : Address v g) : charge a = (I.map (fun i=>if decide (a∈markAddresses (W i)) then cap else 0)).sum := by
    dsimp only [charge]
    rw [←rat_sum_const (I.filter _) cap,sum_filter_as_ite]
  rw [List.map_congr_left (fun a _=>e a),rat_sum_map_swap]
  calc
    _ ≤ (I.map (fun _=>((2*k:Nat):Rat)*cap)).sum := by
      apply rat_sum_map_le
      intro i hi
      rw [←sum_filter_as_ite,rat_sum_const]
      apply Rat.mul_le_mul_of_nonneg_right _ cap0
      apply Rat.natCast_le_natCast.mpr
      have b := List.Nodup.length_le_of_subset (nd.filter (fun a=>decide (a∈markAddresses (W i)))) (l₂:=markAddresses (W i))
        (fun _ hu=>of_decide_eq_true (List.mem_filter.mp hu).2)
      exact Nat.le_trans b (Nat.le_trans (mark_addresses_length (W i)) (Nat.mul_le_mul_left 2 (few i hi)))
    _ = (I.length:Rat)*((2*k:Nat):Rat)*cap := by rw [rat_sum_const,Rat.mul_assoc]

end BHPT.PathCase.RawThin
