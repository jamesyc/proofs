module
public import BHPT.AtomPositionLaw

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary

theorem label_tuples_distinct (v d : Nat) : (labelTuples v d).Nodup := by
  induction d with
  | zero => simp [labelTuples]
  | succ d ih =>
    simp only [labelTuples]
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro x _
      exact List.pairwise_map.mpr (ih.imp (fun hn e => hn (List.cons.inj e).2))
    · exact (List.nodup_finRange v).imp (fun h x hx y hy eq => by
        obtain ⟨A,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨B,_,rfl⟩ := List.mem_map.mp hy
        exact h (List.cons.inj eq).1)

theorem label_two_ordered_coordinates (v d j k : Nat)
    (ordered : j<k) (inside : k<d) (p q : Fin v→Bool) :
    (labelTuples v d).countP (fun T => anyAt j p T && anyAt k q T)=
      ((List.finRange v).countP p)*((List.finRange v).countP q)*v^(d-2) := by
  induction d generalizing j k with
  | zero => omega
  | succ d ih =>
    have dn : d+1-2=d-1 := by omega
    simp only [labelTuples,List.countP_flatMap,List.countP_map,Function.comp_def,dn]
    cases k with
    | zero => omega
    | succ k =>
      have kD : k<d := by omega
      cases j with
      | zero =>
        have E (x : Fin v) (_ : x∈List.finRange v) :
            (labelTuples v d).countP (fun T => anyAt 0 p (x::T) && anyAt (k+1) q (x::T))=
              if p x then ((List.finRange v).countP q)*v^(d-1) else 0 := by
          change (labelTuples v d).countP (fun T => p x && anyAt k q T)=_
          cases p x
          · simp
          · simp only [Bool.true_and,ite_true]
            exact tuple_coordinate_count v d k kD q
        rw [List.map_congr_left E,sum_if_const_nat,Nat.mul_assoc]
      | succ j =>
        have E (x : Fin v) (_ : x∈List.finRange v) :
            (labelTuples v d).countP (fun T => anyAt (j+1) p (x::T) && anyAt (k+1) q (x::T))=
              ((List.finRange v).countP p)*((List.finRange v).countP q)*v^(d-2) :=
          ih j k (by omega) kD
        rw [List.map_congr_left E,DegreeLedger.sum_map_const,List.length_finRange]
        have exponent : d-1=(d-2)+1 := by omega
        conv => rhs; rw [exponent,Nat.pow_succ]
        ac_rfl

theorem label_singleton_card {v : Nat} (z : Fin v) :
    ((List.finRange v).countP (fun x => decide (x=z)))=1 := by
  rw [List.countP_eq_length_filter]
  have E : ((List.finRange v).filter (fun x => decide (x=z))).Perm [z] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun x => by simp)
  exact E.length_eq

theorem one_exact_tuple_role_count {v : Nat} (d i : Nat) (fit : i<d) (z : Fin v) :
    (labelTuples v d).countP (anyAt i (fun y => decide (y=z)))=v^(d-1) := by
  rw [tuple_coordinate_count v d i fit,label_singleton_card,Nat.one_mul]

theorem two_exact_tuple_roles_count {v : Nat} (d i k : Nat) (one : i<d) (two : k<d)
    (diff : i≠k) (z w : Fin v) :
    (labelTuples v d).countP (fun L =>
      anyAt i (fun y => decide (y=z)) L && anyAt k (fun y => decide (y=w)) L)=v^(d-2) := by
  by_cases lt : i<k
  · rw [label_two_ordered_coordinates v d i k lt two,label_singleton_card,label_singleton_card,Nat.one_mul]
  · have E : (fun (L : List (Fin v)) =>
        anyAt i (fun y => decide (y=z)) L && anyAt k (fun y => decide (y=w)) L)=
          fun L => anyAt k (fun y => decide (y=w)) L && anyAt i (fun y => decide (y=z)) L :=
      funext (fun _ => Bool.and_comm ..)
    rw [E,label_two_ordered_coordinates v d k i (by omega) one,
      label_singleton_card,label_singleton_card,Nat.one_mul]

theorem AtomRealization.tuple_injective {v g : Nat} {S : AtomTemplate v g}
    {R R' : AtomRealization S} (eq : R.tuple=R'.tuple) : R=R' := by
  have q := congrArg (tupleRealization S) eq
  rw [R.recovered_by_tuple,R'.recovered_by_tuple] at q
  exact Option.some.inj q

theorem all_atom_realizations_nodup {v g : Nat} (S : AtomTemplate v g) : (allAtomRealizations S).Nodup := by
  unfold allAtomRealizations
  apply List.pairwise_filterMap.mpr
  exact (label_tuples_distinct v S.free).imp (fun h x hx y hy eq => by
    subst y
    -- Any nonempty candidate is represented by exactly its own
    -- free-role tuple.
    apply h
    have tuple_eq L (hL : tupleRealization S L=some x) : L=x.tuple := by
      classical
      unfold tupleRealization at hL
      split at hL
      · rename_i len
        dsimp only at hL
        split at hL
        · split at hL
          · have e := Option.some.inj hL
            subst x
            apply List.ext_getElem (by simpa only [AtomRealization.tuple,List.length_ofFn] using len)
            intro i iL iX
            simp [AtomRealization.tuple,tuple_placement_on_slot]
          · simp at hL
        · simp at hL
      · simp at hL
    exact (tuple_eq _ hx).trans (tuple_eq _ hy).symm)

end BHPT.AtomPrep
