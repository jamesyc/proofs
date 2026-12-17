module
public import BHPT.AtomCandidate

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble PinMerge
variable {v g j : Nat}

def tuplePlacement (S : AtomTemplate v g) (L : List (Fin v)) (len : L.length=S.free) :
    Fin (S.free+S.fixed)→Fin v :=
  Fin.addCases (fun x => L[x.val]'(len.symm ▸ x.isLt)) S.anchor

theorem tuple_placement_on_slot (S : AtomTemplate v g) (L : List (Fin v)) (len : L.length=S.free)
    (x : Fin S.free) :
    tuplePlacement S L len (Fin.castAdd S.fixed x)=L[x.val]'(len.symm ▸ x.isLt) := by
  simp only [tuplePlacement,Fin.addCases_left]

theorem tuple_placement_on_anchor (S : AtomTemplate v g) (L : List (Fin v)) (len : L.length=S.free)
    (x : Fin S.fixed) :
    tuplePlacement S L len (Fin.natAdd S.free x)=S.anchor x := by
  simp only [tuplePlacement,Fin.addCases_right]

noncomputable def tupleRealization (S : AtomTemplate v g) (L : List (Fin v)) :
    Option (AtomRealization S) := by
  classical
  exact if len : L.length=S.free then
    let f := tuplePlacement S L len
    if inj : ∀ a b,f a=f b→a=b then
      let e : Edge.Embedding (S.free+S.fixed) v := ⟨f,fun {_ _} h => inj _ _ h⟩
      if p : (∀ x : Fin S.free,S.slotOK (f (Fin.castAdd S.fixed x))=true) ∧
        (∀ e'∈S.graph.edges,S.edgeOK (Edge.map e e')=true) then
        some ⟨e,tuple_placement_on_anchor S L len,p.1,p.2⟩
      else none
    else none
  else none

def AtomRealization.tuple {S : AtomTemplate v g} (R : AtomRealization S) : List (Fin v) :=
  List.ofFn (fun x : Fin S.free => R.embedding.toFun (Fin.castAdd S.fixed x))

theorem AtomRealization.tuple_length {S : AtomTemplate v g} (R : AtomRealization S) :
    R.tuple.length=S.free := List.length_ofFn

theorem AtomRealization.tuple_images {S : AtomTemplate v g} (R : AtomRealization S) :
    tuplePlacement S R.tuple R.tuple_length=R.embedding.toFun := by
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro a
    simp only [tuple_placement_on_slot,AtomRealization.tuple,List.getElem_ofFn]
  · intro a
    rw [tuple_placement_on_anchor,R.attends]

theorem AtomRealization.eq_of_embedding {S : AtomTemplate v g} {R R' : AtomRealization S}
    (h : R.embedding.toFun=R'.embedding.toFun) : R=R' := by
  cases R with
  | mk E E1 E2 E3 =>
    cases R' with
    | mk E' F1 F2 F3 =>
      obtain ⟨e,g⟩ := E
      obtain ⟨e',g'⟩ := E'
      change e=e' at h
      subst e'
      rfl

theorem AtomRealization.recovered_by_tuple {S : AtomTemplate v g} (R : AtomRealization S) :
    tupleRealization S R.tuple=some R := by
  classical
  unfold tupleRealization
  rw [dite_eq_left R.tuple_length]
  dsimp only
  simp only [R.tuple_images]
  have e : ∀ a b,R.embedding.toFun a=R.embedding.toFun b→a=b := fun _ _ h => R.embedding.injective h
  rw [dite_eq_left e]
  have same : { toFun := R.embedding.toFun, injective := fun {_ _} h => e _ _ h :
      Edge.Embedding (S.free+S.fixed) v }=R.embedding := by rfl
  have valid :
      (∀ x : Fin S.free,S.slotOK (R.embedding.toFun (Fin.castAdd S.fixed x))=true) ∧
        (∀ e'∈S.graph.edges,S.edgeOK
          (Edge.map ⟨R.embedding.toFun,fun {_ _} h => e _ _ h⟩ e')=true) := by
    rw [same]
    exact ⟨R.slotsAllowed,R.edgesAllowed⟩
  rw [dite_eq_left valid,Option.some.injEq]

/-- List every possible legal free image on this ordinary atom; the
fixed boundary is never enumerated as extra unknown coordinates. -/
noncomputable def allAtomRealizations (S : AtomTemplate v g) : List (AtomRealization S) :=
  (labelTuples v S.free).filterMap (tupleRealization S)

theorem all_atom_realizations_complete {S : AtomTemplate v g} (R : AtomRealization S) :
    R∈allAtomRealizations S :=
  List.mem_filterMap.mpr ⟨R.tuple,
    R.tuple_length ▸ label_tuple_complete R.tuple, R.recovered_by_tuple⟩

theorem all_atom_realizations_count (S : AtomTemplate v g) :
    (allAtomRealizations S).length≤v^S.free := by
  rw [←label_tuple_count v S.free]
  exact List.length_filterMap_le ..

noncomputable def nativeAtomChoices (S : Fin j→AtomTemplate v g) : List (AtomChoice S) :=
  (List.finRange j).flatMap fun a => (allAtomRealizations (S a)).map (Sigma.mk a)

theorem native_atom_choices_complete {S : Fin j→AtomTemplate v g} (a : Fin j)
    (R : AtomRealization (S a)) : (Sigma.mk a R : AtomChoice S)∈nativeAtomChoices S :=
  List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨R,all_atom_realizations_complete R,rfl⟩⟩

theorem native_atom_choices_rank {S : Fin j→AtomTemplate v g} (K : Nat)
    (sz : ∀ a,(S a).free≤K) (i : Fin (nativeAtomChoices S).length) :
    ((atomChoiceHypergraph (nativeAtomChoices S)).support i).length≤2*K+2 := by
  have h := (nativeAtomChoices S)[i.val].2.footprint_rank (nativeAtomChoices S)[i.val].1
  have d := sz (nativeAtomChoices S)[i.val].1
  exact Nat.le_trans h (by omega)

end BHPT.AtomPrep
