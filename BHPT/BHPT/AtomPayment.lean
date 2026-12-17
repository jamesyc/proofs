module
public import BHPT.AtomCandidate

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

def AtomChoice.edges (a : AtomChoice S) : List (Edge v) := a.2.edges

def AtomChoice.slots (a : AtomChoice S) : List (Fin g×Fin v) :=
  a.2.slots.map (fun z => ((S a.1).guest,z))

theorem AtomChoice.slots_distinct (a : AtomChoice S) : a.slots.Nodup :=
  List.pairwise_map.mpr (a.2.slots_distinct.imp (fun ne eq => ne (Prod.mk.inj eq).2))

def paidChoices (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    List (AtomChoice S) := A.matching.map (fun e => T[e.val])

theorem paid_jobs_distinct (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    ((paidChoices T A).map Sigma.fst).Nodup := by
  unfold paidChoices
  rw [List.map_map]
  apply List.pairwise_map.mpr (A.disjoint.imp ?_)
  intro a b disj ne
  have aMem : jobToken T[a.val].1∈(atomChoiceHypergraph T).support a := List.mem_cons_self ..
  have bMem : jobToken T[b.val].1∈(atomChoiceHypergraph T).support b := List.mem_cons_self ..
  change T[a.val].1=T[b.val].1 at ne
  rw [←ne] at bMem
  exact disj _ aMem bMem

theorem paid_edges_distinct (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    ((paidChoices T A).flatMap AtomChoice.edges).Nodup := by
  unfold paidChoices
  rw [List.flatMap_map]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => T[a.val].2.edges_distinct,A.disjoint.imp ?_⟩
  intro a b disj e he f hf eq
  subst f
  exact disj (physicalToken j e) (T[a.val].2.edge_in_footprint T[a.val].1 he)
    (T[b.val].2.edge_in_footprint T[b.val].1 hf)

theorem paid_guest_slots_distinct (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    ((paidChoices T A).flatMap AtomChoice.slots).Nodup := by
  unfold paidChoices
  rw [List.flatMap_map]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => T[a.val].slots_distinct,A.disjoint.imp ?_⟩
  intro a b disj e he f hf eq
  subst f
  change e∈T[a.val].slots at he
  change e∈T[b.val].slots at hf
  obtain ⟨x,hx,E⟩ := List.mem_map.mp he
  obtain ⟨y,hy,F⟩ := List.mem_map.mp hf
  have p : freeSlotToken j e.1 e.2∈(atomChoiceHypergraph T).support a := by
    rw [←E]
    exact T[a.val].2.slot_in_footprint T[a.val].1 hx
  have q : freeSlotToken j e.1 e.2∈(atomChoiceHypergraph T).support b := by
    rw [←F]
    exact T[b.val].2.slot_in_footprint T[b.val].1 hy
  exact disj _ p q

/-- Every demanded ordinary atom is realized exactly once. The
native resources paid are the actual edges and free vertices, not
the fictitious private coordinates used for rank padding. -/
structure PaidOrdinaryAtoms (S : Fin j→AtomTemplate v g) where
  choices : List (AtomChoice S)
  allJobs : (choices.map Sigma.fst).Perm (List.finRange j)
  edgesDistinct : (choices.flatMap AtomChoice.edges).Nodup
  slotsDistinct : (choices.flatMap AtomChoice.slots).Nodup

def AtomCovers (T : List (AtomChoice S)) (M : State (atomChoiceHypergraph T)) : Prop :=
  ∀ a : Fin j,∃ e∈M.matching, (T[e.val]).1=a

theorem pay_ordinary_atoms (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) (all : AtomCovers T A) :
    Nonempty (PaidOrdinaryAtoms S) := by
  refine ⟨⟨paidChoices T A,?_,paid_edges_distinct T A,paid_guest_slots_distinct T A⟩⟩
  apply (List.perm_ext_iff_of_nodup (paid_jobs_distinct T A) (List.nodup_finRange _)).mpr
  intro a
  constructor
  · intro _
    exact List.mem_finRange _
  · intro _
    obtain ⟨k,hk,eq⟩ := all a
    exact List.mem_map.mpr ⟨T[k.val],List.mem_map.mpr ⟨k,hk,rfl⟩,eq⟩

theorem pay_edges_in_allowed_rows (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    ∀ e∈(paidChoices T A).flatMap AtomChoice.edges,
      ∃ a : AtomChoice S, a∈paidChoices T A ∧ (S a.1).edgeOK e=true := by
  intro e he
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp he
  change e∈a.2.edges at mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ⟨a,ha,a.2.edgesAllowed x hx⟩

/-- Backup rows use the complement of committed resources, which
can be larger than the nibble's active set. Both actual payment
lists may be joined as soon as their native footprints are
disjoint. Dropped but unpaid resources are not counted as used. -/
def join_atom_matchings (T : List (AtomChoice S)) (A B : State (atomChoiceHypergraph T))
    (fresh : ∀ e∈A.matching,∀ f∈B.matching,Away (atomChoiceHypergraph T) e f) :
    State (atomChoiceHypergraph T) where
  matching := A.matching++B.matching
  disjoint := List.pairwise_append.mpr ⟨A.disjoint,B.disjoint,fresh⟩
  active x := A.active x && B.active x
  unused := by
    intro e he x hx
    rcases List.mem_append.mp he with mem|mem
    · rw [A.unused e mem x hx,Bool.false_and]
    · rw [B.unused e mem x hx,Bool.and_false]

theorem backup_atom_covers (T : List (AtomChoice S)) (A B : State (atomChoiceHypergraph T))
    (fresh : ∀ e∈A.matching,∀ f∈B.matching,Away (atomChoiceHypergraph T) e f)
    (paid : ∀ a : Fin j,
      (∃ e∈A.matching,(T[e.val]).1=a) ∨ (∃ e∈B.matching,(T[e.val]).1=a)) :
    AtomCovers T (join_atom_matchings T A B fresh) := by
  intro a
  rcases paid a with ⟨e,he,eq⟩|⟨e,he,eq⟩
  · exact ⟨e,List.mem_append_left _ he,eq⟩
  · exact ⟨e,List.mem_append_right _ he,eq⟩

end BHPT.AtomPrep
