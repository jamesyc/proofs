module
public import BHPT.AtomLiveReadBudget

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {v g c : Nat}

theorem AtomTupleForecast.color_width_bound (J : AtomTupleForecast v g c)
    (stock : NativePort v g→ColorStock c) (st : NativePort v g→VacancyState)
    (x : ColorAddress (NativePort v g) c) :
    addressWidth (J.colorRows stock st) x≤((J.tags.length*2*v^(J.free-1):Nat):Rat)*J.range := by
  have e (u : NativePort v g×Fin c) (hu : x∈(colorTapeTag stock st u).addresses) :
      PairWithin (fun _ _ : Name v g => False) 0 (atomPair (literalPort x.1)) (atomPair (literalPort u.1)) := by
    have eq := color_addresses_one_port stock u.1 hu
    rw [eq]
    exact pair_self _ _ _
  simpa only [AtomTupleForecast.colorRows,Nat.pow_zero,Nat.mul_one] using
    J.live_row_width (colorTapeTag stock st) (finite_color_term_unit stock st)
      (fun _ _ => False) (fun _ => []) (fun h => False.elim h) 0 (fun _ => Nat.zero_le _) 0 x
      (atomPair (literalPort x.1)) e

theorem AtomTupleForecast.color_total_bound (J : AtomTupleForecast v g c)
    (stock : NativePort v g→ColorStock c) (st : NativePort v g→VacancyState)
    (U : List (NativePort v g)) (nd : U.Nodup) :
    rangeTotal (colorTapeAddresses stock U) (J.colorRows stock st)≤
      ((v^J.free*(J.tags.length*(c+1)):Nat):Rat)*J.range := by
  refine J.live_row_total _ (finite_color_term_unit stock st) _ (color_tape_addresses_nodup stock U nd) (c+1) ?_
  intro t
  change ((stock t.1).positivePalette.map (fun j => (t.1,j))).length≤c+1
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (by simp [ColorStock.alphabet])

theorem NativeBank.merge_tag_read_near (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (n d : Nat) (keep : NativePort v g→Bool)
    (stock : NativePort v g→ColorStock c)
    (x : PlanAddress (B.prepared n keep).colored.length) (t : NativePort v g×Fin c)
    (read : x∈(B.fiberColorRead n d keep t.1 (stock t.1) t.2).addresses) :
    PairWithin (hubIncidence home) (2*(n*(d+1))+1)
      (B.fiberName home names n keep (labelKey x)).pair (atomPair (literalPort t.1)) := by
  let P := B.prepared n keep
  let l : Fin P.colored.length→Line (Edge.complete v).length (slotTable g v).length := fun j => P.colored[j.val].1
  change x∈groupReadSet l n d (markCopies l (fun e => decide (touch t.1 e))) at read
  obtain ⟨k,hk,kr⟩ := List.mem_flatMap.mp read
  let Q := B.fiberProjection home names n keep
  have step := pair_reverse Q.symmetric (Q.read_cone (plan_read_mem.mp kr).2)
  exact pair_join step
    (B.fiber_port_proxy home names n keep t.1 k (of_decide_eq_true (List.mem_filter.mp hk).2))

theorem NativeBank.merge_tag_read_card (B : NativeBank v g) (n d : Nat) (keep : NativePort v g→Bool)
    (stock : NativePort v g→ColorStock c) (t : NativePort v g×Fin c) :
    (B.fiberColorRead n d keep t.1 (stock t.1) t.2).addresses.length≤
      2^n*(copyConeBudget (2^n) n d*(2*2^n)) := by
  let P := B.prepared n keep
  let l : Fin P.colored.length→Line (Edge.complete v).length (slotTable g v).length := fun j => P.colored[j.val].1
  let A := markCopies l (fun e => decide (touch t.1 e))
  change (A.flatMap (planReadSet l n d)).length≤_
  have degree := protected_plan_degree P (B.live_nonneg keep) (B.live_cap keep)
  have a : A.length≤2^n := by
    change (copyPortList l t.1).length≤_
    rw [copy_port_list_length]
    exact degree t.1
  exact Nat.le_trans (flatMap_length_bound A (planReadSet l n d) _ (fun x _ =>
    actual_plan_read_card (2^n) n d degree x)) (Nat.mul_le_mul_right _ a)

theorem AtomTupleForecast.merge_width_bound (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (home : Fin g→Fin v→Prop) (names : B.named home)
    (n d : Nat) (keep : NativePort v g→Bool) (stock : NativePort v g→ColorStock c)
    (E : Name v g→List (Name v g)) (D : Nat)
    (cover : ∀ {x y},hubIncidence home x y→y∈E x) (cap : ∀ x,(E x).length≤D)
    (x : PlanAddress (B.prepared n keep).colored.length) :
    addressWidth (J.mergeRows B n d keep stock) x≤
      ((J.tags.length*(2*(D+1)^(2*(n*(d+1))+1))*v^(J.free-1):Nat):Rat)*J.range :=
  J.live_row_width _ (fiber_color_term_unit B n d keep stock) (hubIncidence home) E cover D cap _
    x (B.fiberName home names n keep (labelKey x)).pair (fun t => B.merge_tag_read_near home names n d keep stock x t)

theorem AtomTupleForecast.merge_total_bound (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (n d : Nat) (keep : NativePort v g→Bool) (stock : NativePort v g→ColorStock c) :
    rangeTotal (planAddresses (B.prepared n keep).colored.length n) (J.mergeRows B n d keep stock)≤
      ((v^J.free*(J.tags.length*(2^n*(copyConeBudget (2^n) n d*(2*2^n)))):Nat):Rat)*J.range :=
  J.live_row_total _ (fiber_color_term_unit B n d keep stock) _ (plan_addresses_nodup ..) _
    (B.merge_tag_read_card n d keep stock)

end BHPT.AtomPrep.PinMerge
