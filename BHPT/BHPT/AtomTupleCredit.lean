module
public import BHPT.AtomTupleFibres
public import BHPT.AtomNormalizedStock

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {α : Type} {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem event_mass_tuple_credit (L : List α) (tup : α→List (Fin v)) (w : α→Rat)
    (d : Nat) (legal : ∀ x∈L,tup x∈labelTuples v d) (unique : (L.map tup).Nodup)
    (test : List (Fin v)→Bool) (P : α→Prop)
    (covers : ∀ x∈L,P x→test (tup x)=true)
    (C : Rat) (C0 : 0≤C) (bound : ∀ x∈L,w x≤C) :
    eventMass L w P≤((labelTuples v d).countP test:Rat)*C := by
  classical
  let G := L.filter fun x => decide (P x)
  have cap : G.length≤(labelTuples v d).countP test := by
    have N : (G.map tup).Nodup := unique.sublist ((List.filter_sublist).map tup)
    have c : (G.map tup).length≤((labelTuples v d).filter test).length := by
      apply N.length_le_of_subset
      intro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      have mem := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨legal x mem.1,covers x mem.1 (of_decide_eq_true mem.2)⟩
    simpa only [List.length_map,List.countP_eq_length_filter] using c
  have e : eventMass L w P=(G.map w).sum := by
    unfold eventMass
    have E : (fun x => if P x then w x else 0)=(fun x => if decide (P x) then w x else 0) := by
      funext x
      by_cases h : P x <;> simp [h]
    rw [E,←sum_filter_as_ite]
  rw [e]
  have h := rat_sum_map_le G w (fun _ => C) (fun x hx => bound x (List.mem_filter.mp hx).1)
  rw [rat_sum_const] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap) C0)

theorem native_atom_choices_nodup (S : Fin j→AtomTemplate v g) : (nativeAtomChoices S).Nodup := by
  unfold nativeAtomChoices
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a _
    apply List.pairwise_map.mpr
    exact (all_atom_realizations_nodup (S a)).imp (fun n e => by cases e; exact n rfl)
  · exact (List.nodup_finRange j).imp (fun ne x hx y hy e => by
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst e))

theorem candidate_tuple_injection (T : List (AtomChoice S)) (a : Fin j) (L : List (Fin T.length))
    (d : L.Nodup) (t : T.Nodup) (R : Fin T.length→AtomRealization (S a))
    (same : ∀ f∈L,T[f.val]=(⟨a,R f⟩ : AtomChoice S)) : (L.map fun f => (R f).tuple).Nodup := by
  apply List.pairwise_map.mpr (d.imp_of_mem ?_)
  intro f h hf hh ne eq
  have sameR := AtomRealization.tuple_injective eq
  have sameT : T[f.val]=T[h.val] := (same f hf).trans ((congrArg (Sigma.mk a) sameR).trans (same h hh).symm)
  exact ne (Fin.ext (t.getElem_inj.mp sameT))

theorem AtomRealization.tuple_at_role {v g : Nat} {Q : AtomTemplate v g}
    (R : AtomRealization Q) (x : Fin Q.free) (z : Fin v) :
    anyAt x.val (fun y => decide (y=z)) R.tuple=true ↔ R.atFree x=z := by
  have h : x.val<R.tuple.length := R.tuple_length.symm ▸ x.isLt
  unfold anyAt
  rw [List.getElem?_eq_getElem h]
  simp only [Option.any_some,AtomRealization.tuple,List.getElem_ofFn,decide_eq_true_eq,AtomRealization.atFree]

theorem actual_tuple_one_credit (T : List (AtomChoice S)) (a : Fin j) (L : List (Fin T.length))
    (R : Fin T.length→AtomRealization (S a)) (d : L.Nodup) (t : T.Nodup)
    (same : ∀ f∈L,T[f.val]=(⟨a,R f⟩ : AtomChoice S))
    (w : Fin T.length→Rat) (C : Rat) (C0 : 0≤C) (bound : ∀ f∈L,w f≤C)
    (x : Fin (S a).free) (z : Fin v) :
    eventMass L w (fun f => (R f).atFree x=z)≤((v^((S a).free-1):Nat):Rat)*C := by
  rw [←one_exact_tuple_role_count (S a).free x.val x.isLt z]
  exact event_mass_tuple_credit L (fun f => (R f).tuple) w (S a).free
    (fun f _ => (R f).tuple_length ▸ label_tuple_complete (R f).tuple)
    (candidate_tuple_injection T a L d t R same)
    (anyAt x.val (fun y => decide (y=z))) _ (fun f _ h => ((R f).tuple_at_role x z).mpr h)
    C C0 bound

theorem actual_tuple_two_credit (T : List (AtomChoice S)) (a : Fin j) (L : List (Fin T.length))
    (R : Fin T.length→AtomRealization (S a)) (d : L.Nodup) (t : T.Nodup)
    (same : ∀ f∈L,T[f.val]=(⟨a,R f⟩ : AtomChoice S))
    (w : Fin T.length→Rat) (C : Rat) (C0 : 0≤C) (bound : ∀ f∈L,w f≤C)
    (x y : Fin (S a).free) (ne : x≠y) (z w' : Fin v) :
    eventMass L w (fun f => (R f).atFree x=z ∧ (R f).atFree y=w')≤((v^((S a).free-2):Nat):Rat)*C := by
  rw [←two_exact_tuple_roles_count (S a).free x.val y.val x.isLt y.isLt (fun p => ne (Fin.ext p)) z w']
  exact event_mass_tuple_credit L (fun f => (R f).tuple) w (S a).free
    (fun f _ => (R f).tuple_length ▸ label_tuple_complete (R f).tuple)
    (candidate_tuple_injection T a L d t R same)
    (fun Q => anyAt x.val (fun y => decide (y=z)) Q && anyAt y.val (fun b => decide (b=w')) Q) _
    (fun f _ h => Bool.and_eq_true_iff.mpr ⟨((R f).tuple_at_role x z).mpr h.1,
      ((R f).tuple_at_role y w').mpr h.2⟩)
    C C0 bound

end BHPT.AtomPrep
