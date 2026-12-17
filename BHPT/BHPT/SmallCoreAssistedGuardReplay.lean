module
public import BHPT.SmallCoreAssistedDebitUpdate
public import BHPT.SmallCoreAssistedPrep

@[expose] public section

namespace BHPT.SmallCore.Assisted

abbrev DirectedSystem (w : Nat) := List (Fin w×Fin w)

def outDegree (E : DirectedSystem w) (x : Fin w) : Nat := usage E x

def inDegree (E : DirectedSystem w) (x : Fin w) : Nat :=
  (E.filter (fun r => decide (r.2=x))).length

def incidentTo (E : DirectedSystem w) (x y : Fin w) : Prop :=
  (x,y)∈E ∨ (y,x)∈E

theorem incident_append (E F : DirectedSystem w) (x y : Fin w) :
    incidentTo (E++F) x y↔incidentTo E x y ∨ incidentTo F x y := by
  simp only [incidentTo,List.mem_append]
  grind

def neverCenter (E : DirectedSystem w) (x : Fin w) : Prop :=
  ∀ r∈E,r.1≠x

theorem never_append {E F : DirectedSystem w} {x : Fin w}
    (e : neverCenter E x) (f : neverCenter F x) : neverCenter (E++F) x :=
  fun r h => (List.mem_append.mp h).elim (e r) (f r)

def guardsDisjoint (E : DirectedSystem w) (a b : Fin w) : Prop :=
  ∀ x,¬(incidentTo E a x ∧ incidentTo E b x)

/-- The exact compatible pair certificate. Both targets occur in the
new system with different centers, and both centers had both edges
available in the *same* prior ledger. -/
structure PairReceipt (E F : DirectedSystem w) (a b : Fin w) where
  first : Fin w
  second : Fin w
  apart : first≠second
  aEdge : (first,a)∈F
  bEdge : (second,b)∈F
  clearFirst : ¬incidentTo E b first
  clearSecond : ¬incidentTo E a second

theorem in_unique {F : DirectedSystem w} (heads : (F.map Prod.snd).Nodup)
    {a b x : Fin w} (ha : (a,x)∈F) (hb : (b,x)∈F) : a=b := by
  obtain ⟨i,hi⟩ := List.get_of_mem ha
  obtain ⟨j,hj⟩ := List.get_of_mem hb
  have eq : (F.map Prod.snd)[i.val]'(by simp)=(F.map Prod.snd)[j.val]'(by simp) := by
    simp [List.getElem_map,←List.get_eq_getElem,hi,hj]
  have ij : i=j := Fin.ext (heads.eq_of_getElem_eq _ _ eq)
  exact congrArg Prod.fst (hi.symm.trans (ij ▸ hj))

/-- A true paid pair preserves the disjoint-neighborhood invariant.
The two new noncolliding edges must be fresh against the other guard's
*old* neighborhood; mere individual edge freshness is insufficient. -/
theorem replay_pair {E F : DirectedSystem w} {a b : Fin w}
    (past : guardsDisjoint E a b) (quietA : neverCenter F a) (quietB : neverCenter F b)
    (headDistinct : (F.map Prod.snd).Nodup) (rec : PairReceipt E F a b) :
    guardsDisjoint (E++F) a b := by
  intro x h
  have A := (incident_append E F a x).mp h.1
  have B := (incident_append E F b x).mp h.2
  have nextA (v : incidentTo F a x) : rec.first=x :=
    in_unique headDistinct rec.aEdge (v.resolve_left (fun e => quietA _ e rfl))
  have nextB (v : incidentTo F b x) : rec.second=x :=
    in_unique headDistinct rec.bEdge (v.resolve_left (fun e => quietB _ e rfl))
  rcases A with oa|na <;> rcases B with ob|nb
  · exact past x ⟨oa,ob⟩
  · exact rec.clearSecond ((nextB nb).symm ▸ oa)
  · exact rec.clearFirst ((nextA na).symm ▸ ob)
  · exact rec.apart ((nextA na).trans (nextB nb).symm)

/-- Bad pairs may safely use the current guards. Neither the current
guard nor the unprocessed guard has ever served as a tail, which
makes *every* old edge between them absent. -/
theorem never_center_nonadjacent {E : DirectedSystem w} {x y : Fin w}
    (hx : neverCenter E x) (hy : neverCenter E y) : ¬incidentTo E x y :=
  fun r => r.elim (fun e => hx _ e rfl) (fun e => hy _ e rfl)

def bad_pair_receipt {E F : DirectedSystem w} {a b g₀ g₁ : Fin w} (two : g₀≠g₁)
    (ag : neverCenter E a) (bg : neverCenter E b) (left : neverCenter E g₀) (right : neverCenter E g₁)
    (yesA : (g₀,a)∈F) (yesB : (g₁,b)∈F) : PairReceipt E F a b :=
  ⟨g₀,g₁,two,yesA,yesB,never_center_nonadjacent bg left,never_center_nonadjacent ag right⟩

theorem guard_fallback {E : DirectedSystem w} {a b x : Fin w}
    (guard : guardsDisjoint E a b) :
    ¬incidentTo E a x ∨ ¬incidentTo E b x := by
  by_cases h : incidentTo E a x
  · exact .inr (fun h2 => guard x ⟨h,h2⟩)
  · exact .inl h

structure GuardRun (pending : List (Fin w×Fin w)) (E : DirectedSystem w) (q r : Nat) : Prop where
  never : ∀ p∈pending,neverCenter E p.1 ∧ neverCenter E p.2
  split : ∀ p∈pending,guardsDisjoint E p.1 p.2
  outgoing : ∀ x,outDegree E x≤q/3+q/1000
  incoming : ∀ x,inDegree E x≤r
  mass : E.length≤r*q

theorem guard_mass_empty (pending : List (Fin w×Fin w)) (q : Nat) : GuardRun pending [] q 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp; simp [neverCenter]
  · intro p hp; simp [guardsDisjoint,incidentTo]
  · intro x; simp [outDegree,usage]
  · intro x; simp [inDegree]
  · simp

theorem incoming_one {E : DirectedSystem w} (nd : (E.map Prod.snd).Nodup) (x : Fin w) :
    inDegree E x≤1 := by
  let R := E.map Prod.swap
  have same : inDegree E x=usage R x := by
    unfold inDegree usage R
    rw [List.filter_map,List.length_map]
    rfl
  rw [same]
  apply usage_ones
  simpa [R,List.map_map,Function.comp_def] using nd

/-- Replay a concrete system. The outgoing bound is from refusing a
saturated prior tail; the incoming bound is exact distinct-head usage.
The next state refers to the literal appended payment list. -/
theorem guard_replay {pending : List (Fin w×Fin w)} {E F : DirectedSystem w} {q r : Nat}
    (old : GuardRun pending E q r)
    (heads : (F.map Prod.snd).Nodup)
    (length : F.length≤q)
    (newCap : ∀ x,outDegree F x≤q/1000)
    (below : ∀ p∈F,outDegree E p.1<q/3)
    (quiet : ∀ p∈pending,neverCenter F p.1 ∧ neverCenter F p.2)
    (recv : ∀ p∈pending,Nonempty (PairReceipt E F p.1 p.2)) :
    GuardRun pending (E++F) q (r+1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p pm
    exact ⟨never_append (old.never p pm).1 (quiet p pm).1,
      never_append (old.never p pm).2 (quiet p pm).2⟩
  · intro p pm
    exact replay_pair (old.split p pm) (quiet p pm).1 (quiet p pm).2 heads
      (Classical.choice (recv p pm))
  · intro x
    change usage (E++F) x≤_
    rw [usage_add]
    change outDegree E x+outDegree F x≤_
    by_cases h : ∃ z∈F,z.1=x
    · obtain ⟨z,zm,eq⟩ := h
      have o : outDegree E x<q/3 := eq ▸ below z zm
      have c := newCap x
      omega
    · have z : outDegree F x=0 := zero_usage F x (fun s sm eq => h ⟨s,sm,eq⟩)
      rw [z,Nat.add_zero]
      exact old.outgoing x
  · intro x
    change (List.filter _ (E++F)).length≤_
    rw [List.filter_append,List.length_append]
    change inDegree E x+inDegree F x≤_
    have a := old.incoming x
    have b := incoming_one heads x
    omega
  · have oldSize := old.mass
    rw [List.length_append,Nat.add_mul,Nat.one_mul]
    omega

end BHPT.SmallCore.Assisted
