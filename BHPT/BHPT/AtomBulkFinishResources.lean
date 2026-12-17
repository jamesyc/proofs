module
public import BHPT.AtomBulkFinishConditional

@[expose] public section

/-! # Native marginal accounting for each actual resource

An ordinary role contributes a one-coordinate cylinder. A physical
edge is charged in **both** endpoint orders: the sorted local edge
has a free lower endpoint, while its upper endpoint may be free or a
specified attachment.  In the former case the price is a two-role
cylinder; in the latter case it is either zero or a single-role
cylinder. This accounting uses injectivity, not marginal independence.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern

variable {v g c j : Nat} {S : AtomTemplate v g}

theorem realization_slot_word (R : AtomRealization S) (x : Fin S.free) (y : Fin v) :
    fits (single S.free x.val y) R.tuple=decide (R.atFree x=y) := by
  have l := R.tuple_length
  have e := fits_single R.tuple x.val y (by rw [l]; exact x.isLt)
  rw [l,List.getElem?_eq_getElem (by rw [l];exact x.isLt)] at e
  simp only [AtomRealization.tuple,List.getElem_ofFn,Option.some.injEq] at e
  exact e

theorem realization_double_word (R : AtomRealization S) (x t : Fin S.free)
    (lt : x.val<t.val) (y z : Fin v) :
    indicator (fits (double S.free x.val t.val y z) R.tuple) =
      indicator (decide (R.atFree x=y)) * indicator (decide (R.atFree t=z)) := by
  have l := R.tuple_length
  have e := fits_double R.tuple x.val t.val y z lt (by rw [l]; exact t.isLt)
  unfold atPos at e
  rw [l,List.getElem?_eq_getElem (by rw [l];exact x.isLt),
    List.getElem?_eq_getElem (by rw [l];exact t.isLt)] at e
  simp only [AtomRealization.tuple,List.getElem_ofFn,Option.some.injEq] at e
  exact e

open scoped Classical in
private theorem mark_sum (R : AtomRealization S) (y : Fin v) (test : Fin S.free → Prop)
    [DecidablePred test] :
    ((List.finRange S.free).map fun x => if test x then
      indicator (fits (single S.free x.val y) R.tuple) else 0).sum =
      if ∃ x,test x ∧ R.atFree x=y then 1 else 0 := by
  classical
  have q : ((List.finRange S.free).map R.atFree).Nodup := R.slots_distinct
  have unique := (List.pairwise_map.mp q).imp
    (S := fun x z => (test x ∧ R.atFree x=y) → (test z ∧ R.atFree z=y) → False)
    (fun ne h k => ne (h.2.trans k.2.symm))
  have e := single_indicator_sum (List.finRange S.free) (fun x => test x ∧ R.atFree x=y) unique
  simp only [List.mem_finRange,true_and] at e
  refine Eq.trans ?_ e
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [realization_slot_word]
  by_cases h : test x <;> simp [h,indicator]

theorem slot_sum (R : AtomRealization S) (i : Fin g) (y : Fin v) :
    ((List.finRange S.free).map fun x => if S.guest=i then
      indicator (fits (single S.free x.val y) R.tuple) else 0).sum =
      if S.guest=i ∧ y∈R.slots then 1 else 0 := by
  classical
  have h : (∃ x : Fin S.free,S.guest=i ∧ R.atFree x=y) ↔ S.guest=i ∧ y∈R.slots := by
    constructor
    · rintro ⟨x,a,b⟩
      exact ⟨a,List.mem_map.mpr ⟨x,List.mem_finRange _,b⟩⟩
    · rintro ⟨a,b⟩
      obtain ⟨x,c⟩ := R.slot_role b
      exact ⟨x,a,c⟩
  have e := mark_sum R y (fun _ => S.guest=i)
  simpa only [h] using e

theorem marked_sum {F : Fin j→AtomTemplate v g}
    (a : Fin j) (R : AtomRealization (F a)) (m : BulkMark F) (i : Fin g) (y : Fin v) :
    ((List.finRange (F a).free).map fun x => if (F a).guest=i ∧ m a x=true then
      indicator (fits (single (F a).free x.val y) R.tuple) else 0).sum =
      markedSlot m i y ⟨a,R⟩ := by
  classical
  have h : (∃ x : Fin (F a).free,((F a).guest=i ∧ m a x=true) ∧ R.atFree x=y) ↔
      tupleMark m i y ⟨a,R⟩ := by
    constructor
    · rintro ⟨x,⟨b,c⟩,d⟩
      exact ⟨b,x,c,d⟩
    · rintro ⟨b,x,c,d⟩
      exact ⟨x,⟨b,c⟩,d⟩
  have e := mark_sum R y (fun x => (F a).guest=i ∧ m a x=true)
  simpa only [h,markedSlot] using e

abbrev LocalEdge (S : AtomTemplate v g) := Edge (S.free+S.fixed)

def fixedEnd (S : AtomTemplate v g) (e : LocalEdge S) (h : ¬e.high.val<S.free) :
    Fin S.fixed :=
  ⟨e.high.val-S.free,by have p := e.high.isLt; omega⟩

theorem fixed_end (R : AtomRealization S) (e : LocalEdge S) (h : ¬e.high.val<S.free) :
    R.embedding.toFun e.high=S.anchor (fixedEnd S e h) := by
  have z : e.high=Fin.natAdd S.free (fixedEnd S e h) := by
    apply Fin.ext
    change e.high.val=S.free+(e.high.val-S.free)
    omega
  exact (congrArg R.embedding.toFun z).trans (R.attends _)

/-- None means that the high endpoint (fixed) was not prescribed here. -/
def edgeWord (S : AtomTemplate v g) (e : LocalEdge S) (y z : Fin v) :
    Option (BulkPattern v) :=
  if h : e.high.val<S.free then some (double S.free e.low.val e.high.val y z)
  else if S.anchor (fixedEnd S e h)=z then some (single S.free e.low.val y) else none

def patternScore (b : Option (BulkPattern v)) (X : Trace v) : Rat :=
  match b with
  | none => 0
  | some H => indicator (fits H X)

theorem edge_free (inc : S.freeIncident) (e : LocalEdge S) (m : e∈S.graph.edges) :
    e.low.val<S.free := by
  have l : e.low.val<e.high.val := e.property
  have k := inc e m
  omega

theorem realization_edge_word (R : AtomRealization S) (inc : S.freeIncident)
    (e : LocalEdge S) (m : e∈S.graph.edges) (y z : Fin v) :
    patternScore (edgeWord S e y z) R.tuple=
      if R.embedding.toFun e.low=y ∧ R.embedding.toFun e.high=z then 1 else 0 := by
  let x : Fin S.free := ⟨e.low.val,edge_free inc e m⟩
  have a : R.atFree x=R.embedding.toFun e.low := rfl
  unfold edgeWord
  split
  · rename_i h
    let t : Fin S.free := ⟨e.high.val,h⟩
    have b : R.atFree t=R.embedding.toFun e.high := rfl
    change indicator (fits (double S.free x.val t.val y z) R.tuple)=_
    rw [realization_double_word R x t e.property,a,b]
    by_cases l : R.embedding.toFun e.low=y <;>
      simp [l,indicator,Rat.zero_mul,Rat.one_mul]
  · rename_i h
    rw [fixed_end R e h]
    split
    · rename_i hit
      change indicator (fits (single S.free x.val y) R.tuple)=_
      rw [realization_slot_word,a]
      simp [hit,indicator]
    · rename_i miss
      simp [patternScore,miss]

theorem two_orientations (R : AtomRealization S) (inc : S.freeIncident)
    (e : LocalEdge S) (m : e∈S.graph.edges) (b : Edge v) :
    patternScore (edgeWord S e b.low b.high) R.tuple +
      patternScore (edgeWord S e b.high b.low) R.tuple =
      if Edge.map R.embedding e=b then 1 else 0 := by
  rw [realization_edge_word R inc e m,realization_edge_word R inc e m]
  have ord : b.low.val<b.high.val := b.property
  have ne := b.low_ne_high
  by_cases h : R.embedding.toFun e.low=b.low ∧ R.embedding.toFun e.high=b.high
  · have equal : Edge.map R.embedding e=b := by
      apply Subtype.ext
      unfold Edge.map Edge.ofDistinct
      rw [dite_eq_left (by rw [h.1,h.2];exact ord)]
      exact Prod.ext h.1 h.2
    have avoid : ¬(R.embedding.toFun e.low=b.high ∧ R.embedding.toFun e.high=b.low) :=
      fun k => ne (h.1.symm.trans k.1)
    rw [ite_eq_left h,ite_eq_right avoid,ite_eq_left equal,Rat.add_zero]
  · rw [ite_eq_right h,Rat.zero_add]
    by_cases k : R.embedding.toFun e.low=b.high ∧ R.embedding.toFun e.high=b.low
    · have equal : Edge.map R.embedding e=b := by
        apply Subtype.ext
        unfold Edge.map Edge.ofDistinct
        rw [dite_eq_right (by rw [k.1,k.2];omega)]
        exact Prod.ext k.2 k.1
      rw [ite_eq_left k,ite_eq_left equal]
    · have miss : Edge.map R.embedding e≠b := by
        intro a
        have l := congrArg (fun e : Edge v => e.val) a
        unfold Edge.map Edge.ofDistinct at l
        split at l
        · exact h (Prod.mk.inj l)
        · exact k ⟨(Prod.mk.inj l).2,(Prod.mk.inj l).1⟩
      rw [ite_eq_right k,ite_eq_right miss]

theorem edge_sum (R : AtomRealization S) (inc : S.freeIncident) (b : Edge v) :
    (S.graph.edges.map fun e => patternScore (edgeWord S e b.low b.high) R.tuple +
      patternScore (edgeWord S e b.high b.low) R.tuple).sum =
      if b∈R.edges then 1 else 0 := by
  classical
  have nd := R.edges_distinct
  have m := (List.pairwise_map.mp nd).imp (S := fun e f =>
    Edge.map R.embedding e=b → Edge.map R.embedding f=b → False)
    (fun c h k => c (h.trans k.symm))
  have t := single_indicator_sum S.graph.edges (fun e => Edge.map R.embedding e=b) m
  have q : (∃e∈S.graph.edges,Edge.map R.embedding e=b) ↔ b∈R.edges := List.mem_map.symm
  simp only [q] at t
  refine Eq.trans ?_ t
  exact congrArg List.sum (List.map_congr_left fun e h => two_orientations R inc e h b)

end BHPT.AtomPrep
