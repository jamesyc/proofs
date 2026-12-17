module
public import BHPT.BinaryWitnessExposure

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

abbrev NativeIndex (v g : Nat) := EdgeTag v×Fin g

inductive LocalRead where
  | assignment | direction | slot
  deriving DecidableEq

def LocalRead.bits (s : LocalRead) (t : Term v g) : List (Address v g×Bool) :=
  match s with
  | .assignment => t.assignmentBits
  | .direction => t.slotBits
  | .slot => t.dirBits

theorem LocalRead.rank (s : LocalRead) (t : Term v g) : (s.bits t).length≤2 := by
  cases s <;> simp [LocalRead.bits,Term.assignmentBits,Term.slotBits,Term.dirBits]

def requestIndices (R : Graph v) (y : Fin v) (i : Fin g) : List (NativeIndex v g) :=
  (incidentTags R y).map (fun t => (t,i))

def directionIndices (t : EdgeTag v) (g : Nat) : List (NativeIndex v g) :=
  (List.finRange g).map (fun i => (t,i))

def slotIndices (R : Graph v) (x : Fin v) (i : Fin g) : List (NativeIndex v g) :=
  (incidentTags R x).map (fun t => (t.flip,i))

theorem indices_request_edge {y : Fin v} {i : Fin g} {t : NativeIndex v g}
    (h : t∈requestIndices R y i) : t.1.1∈R.edges := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact incident_tag_edge hz

theorem indices_direction_edge {s : EdgeTag v} (hs : s.1∈R.edges) {t : NativeIndex v g}
    (h : t∈directionIndices s g) : t.1.1∈R.edges := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact hs

theorem indices_slot_edge {x : Fin v} {i : Fin g} {t : NativeIndex v g}
    (h : t∈slotIndices R x i) : t.1.1∈R.edges := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact incident_tag_edge (t := z) hz

def nativeLocalTests (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (F : List (NativeIndex v g)) (valid : ∀ t∈F,t.1.1∈R.edges) (s : LocalRead) :
    List (TestTerm (Address v g)) :=
  F.attach.map fun (t : {t // t∈F}) =>
    ⟨s.bits (nativeTerm a t.val.1 t.val.2),nativeWeight a d t.val.1 t.val.2,
      native_weight_nonneg L d0 d1 η1 (t := t.val.1) (valid t.val t.property) t.val.2⟩

theorem native_local_terms_score (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (F : List (NativeIndex v g)) (valid : ∀ t∈F,t.1.1∈R.edges) (s : LocalRead)
    (ω : Address v g→Bool) :
    score (nativeLocalTests L d0 d1 η1 F valid s) ω=
      (F.map (fun t => nativeWeight a d t.1 t.2*indicator (takes (s.bits (nativeTerm a t.1 t.2)) ω))).sum := by
  unfold score nativeLocalTests
  rw [List.map_map]
  let f (t : NativeIndex v g) := nativeWeight a d t.1 t.2*indicator (takes (s.bits (nativeTerm a t.1 t.2)) ω)
  change ((F.attach.map (f ∘ Subtype.val)).sum)=(F.map f).sum
  rw [←List.map_map,List.attach_map_subtype_val]

theorem native_local_legal (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (F : List (NativeIndex v g)) (valid : ∀ t∈F,t.1.1∈R.edges) (s : LocalRead)
    (t : TestTerm (Address v g)) (ht : t∈nativeLocalTests L d0 d1 η1 F valid s) :
    t.weight≤(4/(d*d*d))/(v:Rat) ∧ t.bits.length≤2 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨native_weight_bound L d0 d1 η1 (valid b.val b.property) b.val.2, s.rank _⟩

theorem singleton_count_by_unique
    {α : Type} (F : List α) (nd : F.Nodup) (p : α→Bool)
    (unique : ∀ x y,x∈F → y∈F → p x=true → p y=true → x=y) :
    (F.filter p).length≤1 := by
  cases h : F.filter p with
  | nil => simp
  | cons x X =>
    have xh : x∈F.filter p := by simp [h]
    have nd' : (F.filter p).Nodup := nd.filter _
    rw [h] at nd'
    have no : X=[] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy => by
      have yh : y∈F.filter p := by rw [h]; exact List.mem_cons_of_mem _ hy
      have e := unique x y (List.mem_filter.mp xh).1 (List.mem_filter.mp yh).1
        (List.mem_filter.mp xh).2 (List.mem_filter.mp yh).2
      exact (List.nodup_cons.mp nd').1 (e.symm ▸ hy))
    simp [no]

theorem isolated_local_terms (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (F : List (NativeIndex v g)) (valid : ∀ t∈F,t.1.1∈R.edges) (s : LocalRead)
    (nd : F.Nodup)
    (single : ∀ b (t u : NativeIndex v g),t∈F→u∈F→
      b∈(s.bits (nativeTerm a t.1 t.2)).map Prod.fst →
      b∈(s.bits (nativeTerm a u.1 u.2)).map Prod.fst → t=u)
    (b : Address v g) :
    ((nativeLocalTests L d0 d1 η1 F valid s).filter (fun t => t.inspects b)).length≤1 := by
  let p (t : NativeIndex v g) := decide (b∈(s.bits (nativeTerm a t.1 t.2)).map Prod.fst)
  have rank := singleton_count_by_unique F nd p (fun t u ht hu pt pu => single b t u ht hu
    (of_decide_eq_true pt) (of_decide_eq_true pu))
  let h : {x // x∈F}→Bool := p ∘ Subtype.val
  unfold nativeLocalTests
  rw [List.filter_map,List.length_map]
  suffices bound : (F.attach.filter h).length≤1 by
    apply Nat.le_trans _ bound
    apply Nat.le_of_eq
    apply congrArg List.length
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,TestTerm.inspects_iff,h,p,decide_eq_true_eq]
  have e : ((F.attach.filter h).map Subtype.val).length=(F.attach.filter h).length := List.length_map _
  rw [←e]
  change ((F.attach.filter (p ∘ Subtype.val)).map Subtype.val).length≤1
  rw [←List.filter_map,List.attach_map_subtype_val]
  exact rank

theorem request_read_isolated (R : Graph v) (a : EdgeTag v→Fin g→Rat) (y : Fin v) (i : Fin g)
    (b : Address v g) (t u : NativeIndex v g)
    (ht : t∈requestIndices R y i) (hu : u∈requestIndices R y i)
    (b₀ : b∈(LocalRead.assignment.bits (nativeTerm a t.1 t.2)).map Prod.fst)
    (b₁ : b∈(LocalRead.assignment.bits (nativeTerm a u.1 u.2)).map Prod.fst) : t=u := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
  suffices h : e=f by rw [h]
  simp only [LocalRead.bits,nativeTerm,Term.assignmentBits,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at b₀ b₁
  rcases b₀ with eq|eq <;> rcases b₁ with ey|ey
  · have edge := Sum.inl.inj (eq.symm.trans ey)
    have tip : e.arc.2=f.arc.2 := by
      obtain ⟨ee,eb⟩ := e
      obtain ⟨ff,fb⟩ := f
      change ee=ff at edge
      subst ff
      have u := incident_tag_tail he
      have w := incident_tag_tail hf
      cases eb <;> cases fb
      · rfl
      · exact False.elim (ee.low_ne_high (w.trans u.symm))
      · exact False.elim (ee.low_ne_high (u.trans w.symm))
      · rfl
    exact unique_incident_tip he hf tip
  · have no := eq.symm.trans ey; cases no
  · have no := eq.symm.trans ey; cases no
  · exact unique_incident_tip he hf (congrArg (fun q : Fin g×Fin v => q.2) (Sum.inr.inj (eq.symm.trans ey)))

theorem direction_read_isolated (a : EdgeTag v→Fin g→Rat) (s : EdgeTag v)
    (b : Address v g) (t u : NativeIndex v g)
    (ht : t∈directionIndices s g) (hu : u∈directionIndices s g)
    (b₀ : b∈(LocalRead.direction.bits (nativeTerm a t.1 t.2)).map Prod.fst)
    (b₁ : b∈(LocalRead.direction.bits (nativeTerm a u.1 u.2)).map Prod.fst) : t=u := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  simp only [LocalRead.bits,nativeTerm,Term.slotBits,List.map_cons,List.map_nil,List.mem_singleton] at b₀ b₁
  have h := congrArg (fun q : Fin g×Fin v => q.1) (Sum.inr.inj (b₀.symm.trans b₁))
  exact Prod.ext rfl h

theorem slot_read_isolated (R : Graph v) (a : EdgeTag v→Fin g→Rat) (x : Fin v) (i : Fin g)
    (b : Address v g) (t u : NativeIndex v g)
    (ht : t∈slotIndices R x i) (hu : u∈slotIndices R x i)
    (b₀ : b∈(LocalRead.slot.bits (nativeTerm a t.1 t.2)).map Prod.fst)
    (b₁ : b∈(LocalRead.slot.bits (nativeTerm a u.1 u.2)).map Prod.fst) : t=u := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
  simp only [LocalRead.bits,nativeTerm,Term.dirBits,List.map_cons,List.map_nil,List.mem_singleton] at b₀ b₁
  have edge : e.1=f.1 := Sum.inl.inj (b₀.symm.trans b₁)
  suffices h : e=f by rw [h]
  obtain ⟨ee,eb⟩ := e
  obtain ⟨ff,fb⟩ := f
  change ee=ff at edge
  subst ff
  have u := incident_tag_tail he
  have w := incident_tag_tail hf
  cases eb <;> cases fb
  · rfl
  · exact False.elim (ee.low_ne_high (w.trans u.symm))
  · exact False.elim (ee.low_ne_high (u.trans w.symm))
  · rfl

end BHPT.TerminalMoments
