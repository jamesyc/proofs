module
public import BHPT.AtomBackupFinish

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble
variable {v g j : Nat} {S : AtomTemplate v g}

def AtomRealization.atFree (R : AtomRealization S) (x : Fin S.free) : Fin v :=
  R.embedding.toFun (Fin.castAdd S.fixed x)

def AtomTemplate.freeIncident (S : AtomTemplate v g) : Prop :=
  ∀ e∈S.graph.edges,e.low.val<S.free ∨ e.high.val<S.free

theorem atom_tree_free_incident (i : Fin g) (Q : Tree) (a : Nat)
    (A : List (Fin a×Fin Q.order)) (nd : A.Nodup) (atMost : A.length≤2)
    (anchor : Fin a→Fin v) (slot : Fin v→Bool) (edge : Edge v→Bool) :
    (atomTemplateOfTree i Q A nd atMost anchor slot edge).freeIncident := by
  intro e he
  rcases List.mem_append.mp he with l|r
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp l
    exact .inr (internal_high f)
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp r
    exact .inl t.2.isLt

theorem AtomRealization.exact_physical (R : AtomRealization S) (a : Fin j) (e : Edge v) :
    physicalToken j e∈R.footprint a ↔ e∈R.edges := by
  constructor
  · intro he
    rcases List.mem_cons.mp he with k|k
    · exact False.elim (job_physical_distinct a e k.symm)
    · rcases List.mem_append.mp k with h|h
      · obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
        exact physical_token_inj eq ▸ hf
      · obtain ⟨z,_,eq⟩ := List.mem_map.mp h
        exact False.elim (physical_slot_distinct e S.guest z eq.symm)
  · exact R.edge_in_footprint a

theorem AtomRealization.exact_guest_slot (R : AtomRealization S) (a : Fin j) (i : Fin g) (z : Fin v) :
    freeSlotToken j i z∈R.footprint a ↔ S.guest=i ∧ z∈R.slots := by
  constructor
  · intro he
    rcases List.mem_cons.mp he with k|k
    · exact False.elim (job_slot_distinct a i z k.symm)
    · rcases List.mem_append.mp k with h|h
      · obtain ⟨f,_,eq⟩ := List.mem_map.mp h
        exact False.elim (physical_slot_distinct f i z eq)
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
        have k := free_slot_token_inj eq
        exact ⟨k.1,k.2 ▸ hx⟩
  · intro h
    rw [←h.1]
    exact R.slot_in_footprint a h.2

theorem AtomRealization.slot_role (R : AtomRealization S) {z : Fin v} (mem : z∈R.slots) :
    ∃ x : Fin S.free,R.atFree x=z := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  exact ⟨x,eq⟩

private theorem placed_edge_labels (R : AtomRealization S) (e : Edge (S.free+S.fixed)) :
    ((Edge.map R.embedding e).low=R.embedding.toFun e.low ∧
      (Edge.map R.embedding e).high=R.embedding.toFun e.high) ∨
    ((Edge.map R.embedding e).low=R.embedding.toFun e.high ∧
      (Edge.map R.embedding e).high=R.embedding.toFun e.low) := by
  unfold Edge.map Edge.ofDistinct
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem AtomRealization.physical_one_role (R : AtomRealization S) (ordinary : S.freeIncident)
    {e : Edge v} (mem : e∈R.edges) : ∃ x : Fin S.free,R.atFree x=e.low ∨ R.atFree x=e.high := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  have item := placed_edge_labels R p
  rcases ordinary p hp with h|h
  · let x : Fin S.free := ⟨p.low.val,h⟩
    have t : Fin.castAdd S.fixed x=p.low := rfl
    exact ⟨x,item.elim (fun z => .inl ((congrArg R.embedding.toFun t).trans z.1.symm))
      (fun z => .inr ((congrArg R.embedding.toFun t).trans z.2.symm))⟩
  · let x : Fin S.free := ⟨p.high.val,h⟩
    have t : Fin.castAdd S.fixed x=p.high := rfl
    exact ⟨x,item.elim (fun z => .inr ((congrArg R.embedding.toFun t).trans z.2.symm))
      (fun z => .inl ((congrArg R.embedding.toFun t).trans z.1.symm))⟩

private theorem non_anchor_is_free (R : AtomRealization S) (a : Fin (S.free+S.fixed))
    (notAnchor : R.embedding.toFun a∉(List.finRange S.fixed).map S.anchor) :
    ∃ x : Fin S.free,R.atFree x=R.embedding.toFun a := by
  revert notAnchor
  refine Fin.addCases ?_ ?_ a
  · intro i _
    exact ⟨i,rfl⟩
  · intro i avoid
    exact False.elim (avoid (List.mem_map.mpr ⟨i,List.mem_finRange _,(R.attends i).symm⟩))

/-- If neither endpoint is an earlier anchor of this atom, paying
the physical edge prescribes two distinct actual free roles. -/
theorem AtomRealization.physical_two_roles (R : AtomRealization S) {e : Edge v} (mem : e∈R.edges)
    (lo : e.low∉(List.finRange S.fixed).map S.anchor)
    (hi : e.high∉(List.finRange S.fixed).map S.anchor) :
    ∃ x y : Fin S.free,x≠y ∧ R.atFree x=e.low ∧ R.atFree y=e.high := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  rcases placed_edge_labels R p with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨x,hx⟩ := non_anchor_is_free R p.low (l ▸ lo)
    obtain ⟨y,hy⟩ := non_anchor_is_free R p.high (h ▸ hi)
    have xl := hx.trans l.symm
    have yh := hy.trans h.symm
    exact ⟨x,y,fun e => (Edge.map R.embedding p).low_ne_high (xl.symm.trans (e ▸ yh)),xl,yh⟩
  · obtain ⟨x,hx⟩ := non_anchor_is_free R p.high (l ▸ lo)
    obtain ⟨y,hy⟩ := non_anchor_is_free R p.low (h ▸ hi)
    have xl := hx.trans l.symm
    have yh := hy.trans h.symm
    exact ⟨x,y,fun e => (Edge.map R.embedding p).low_ne_high (xl.symm.trans (e ▸ yh)),xl,yh⟩

end BHPT.AtomPrep
