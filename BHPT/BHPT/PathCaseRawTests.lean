module
public import BHPT.PathCaseRawCutoff
public import BHPT.BinaryLocalReads
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! Native mixed physical/guest tests on the common A tape. The
vertex summands omit exactly the fixed graph labels; distinct
summands read disjoint true edge and guest-site addresses. -/

namespace BHPT.PathCase
open Coins TerminalMoments BHPT.SmallCore

variable {v g : Nat}
abbrev RawAddress (v g : Nat) := TerminalMoments.Address v g

def rawAddresses (v g : Nat) : List (RawAddress v g) :=
  TerminalMoments.allAddresses (Edge.graphComplete v) g

def rawGraph (ω : RawAddress v g → Bool) : Graph v :=
  ⟨(Edge.complete v).filter (fun e => ω (.inl e)),
    (Edge.complete_nodup v).filter _⟩

def rawAllowed (ω : RawAddress v g → Bool) (i : Fin g) (x : Fin v) : Bool :=
  ω (.inr (i,x))

def rawLaw (p : Rat) (s : Fin g → Rat) : RawAddress v g → Rat
  | .inl _ => p
  | .inr (i,_) => s i

theorem rawLaw_valid (p : Rat) (s : Fin g → Rat)
    (hp : 0≤p ∧ p≤1) (hs : ∀ i,0≤s i ∧ s i≤1) :
    ∀ a∈rawAddresses v g, 0≤rawLaw p s a ∧ rawLaw p s a≤1 := by
  intro a _
  cases a with
  | inl e => exact hp
  | inr ix => exact hs ix.1

theorem raw_adj (ω : RawAddress v g → Bool) {x z : Fin v} (ne : x ≠ z) :
    (rawGraph ω).Adj x z ↔ ω (.inl (Edge.ofDistinct x z ne)) = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp ((rawGraph ω).mem_edge_of_adj ne h)).2
  · intro h
    have complete := Graph.adj_complete.mpr ne
    obtain ⟨e,_,es⟩ := complete
    rcases es with es | es
    · have t : Edge.ofDistinct x z ne = e := by
        obtain ⟨rfl,rfl⟩ := es
        exact Edge.canonical_low_high e
      exact ⟨e,List.mem_filter.mpr ⟨Edge.mem_complete e,t ▸ h⟩,.inl es⟩
    · have t : Edge.ofDistinct x z ne = e := by
        obtain ⟨rfl,rfl⟩ := es
        exact Edge.canonical_high_low e
      exact ⟨e,List.mem_filter.mpr ⟨Edge.mem_complete e,t ▸ h⟩,.inr es⟩

structure RawStar (v g : Nat) where
  centers : List (Fin v)
  flags : List (Fin g × Bool)
  distinct : centers.Nodup
  independent : (flags.map Prod.fst).Nodup

namespace RawStar

variable (C : RawStar v g)

def targets : List (Fin v) := Hall.without (List.finRange v) C.centers

abbrev Target := {z // z∈C.targets}

theorem target_ne (z : C.Target) (x : {x // x∈C.centers}) : x.val ≠ z.val :=
  fun e => (Hall.mem_without.mp z.property).2 (e ▸ x.property)

def centerEdges (z : C.Target) : List (RawAddress v g × Bool) :=
  C.centers.attach.map fun x => (.inl (Edge.ofDistinct x.val z.val (C.target_ne z x)),true)

def slotBits (z : C.Target) : List (RawAddress v g × Bool) :=
  C.flags.map fun i => (.inr (i.1,z.val),i.2)

def bits (z : C.Target) : List (RawAddress v g × Bool) := C.centerEdges z ++ C.slotBits z

def term (z : C.Target) : TestTerm (RawAddress v g) :=
  ⟨C.bits z,(v:Rat)⁻¹,Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr
    (Nat.zero_lt_of_lt z.val.isLt)))⟩

def slab : List (TestTerm (RawAddress v g)) := C.targets.attach.map C.term

theorem mem_center (z : C.Target) {a : RawAddress v g} :
    a∈(C.centerEdges z).map Prod.fst ↔ ∃ q : {x // x∈C.centers},
      a=.inl (Edge.ofDistinct q.val z.val (C.target_ne z q)) := by
  simp only [centerEdges,List.map_map,Function.comp_def,List.mem_map,List.mem_attach,true_and]
  exact ⟨fun ⟨x,e⟩ => ⟨x,e.symm⟩,fun ⟨x,e⟩ => ⟨x,e.symm⟩⟩

theorem mem_slot (z : C.Target) {a : RawAddress v g} :
    a∈(C.slotBits z).map Prod.fst ↔ ∃ q∈C.flags, a=.inr (q.1,z.val) := by
  simp only [slotBits,List.map_map,Function.comp_def,List.mem_map]
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,h,e.symm⟩,fun ⟨x,h,e⟩ => ⟨x,h,e.symm⟩⟩

private theorem edge_end_cases {x z y w : Fin v} (a : x≠z) (b : y≠w)
    (e : Edge.ofDistinct x z a = Edge.ofDistinct y w b) :
    (x=y ∧ z=w) ∨ (x=w ∧ z=y) := by
  unfold Edge.ofDistinct at e
  split at e <;> split at e
  · exact .inl (by simpa only [Subtype.mk.injEq,Prod.mk.injEq] using e)
  · exact .inr (by simpa only [Subtype.mk.injEq,Prod.mk.injEq] using e)
  · have q : z=y ∧ x=w := by simpa only [Subtype.mk.injEq,Prod.mk.injEq] using e
    exact .inr ⟨q.2,q.1⟩
  · have q : z=w ∧ x=y := by simpa only [Subtype.mk.injEq,Prod.mk.injEq] using e
    exact .inl ⟨q.2,q.1⟩

theorem isolated (z w : C.Target) {a : RawAddress v g}
    (z1 : a∈(C.bits z).map Prod.fst) (w1 : a∈(C.bits w).map Prod.fst) : z=w := by
  simp only [bits,List.map_append,List.mem_append] at z1 w1
  rcases z1 with zs | zs <;> rcases w1 with ws | ws
  · obtain ⟨x,hx⟩ := (C.mem_center z).mp zs
    obtain ⟨y,hy⟩ := (C.mem_center w).mp ws
    rcases edge_end_cases (C.target_ne z x) (C.target_ne w y) (Sum.inl.inj (hx.symm.trans hy)) with e|e
    · exact Subtype.ext e.2
    · exact False.elim ((C.target_ne w x) e.1)
  · obtain ⟨x,hx⟩ := (C.mem_center z).mp zs
    obtain ⟨y,_,hy⟩ := (C.mem_slot w).mp ws
    cases hx.symm.trans hy
  · obtain ⟨x,_,hx⟩ := (C.mem_slot z).mp zs
    obtain ⟨y,hy⟩ := (C.mem_center w).mp ws
    cases hx.symm.trans hy
  · obtain ⟨x,_,hx⟩ := (C.mem_slot z).mp zs
    obtain ⟨y,_,hy⟩ := (C.mem_slot w).mp ws
    exact Subtype.ext (congrArg Prod.snd (Sum.inr.inj (hx.symm.trans hy)))

theorem bits_sub (z : C.Target) : (C.bits z).map Prod.fst ⊆ rawAddresses v g := by
  intro a h
  rw [bits,List.map_append,List.mem_append] at h
  rcases h with h | h
  · obtain ⟨x,rfl⟩ := (C.mem_center z).mp h
    exact TerminalMoments.allAddr_edge (Edge.mem_complete _)
  · obtain ⟨q,_,rfl⟩ := (C.mem_slot z).mp h
    exact TerminalMoments.allAddr_slot (Edge.graphComplete v) _

private theorem attach_nd {α : Type} (W : List α) (d : W.Nodup) : W.attach.Nodup := by
  have n : (W.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  exact (List.pairwise_map.mp n).imp fun ne e => ne (congrArg Subtype.val e)

theorem bits_distinct (z : C.Target) : ((C.bits z).map Prod.fst).Nodup := by
  rw [bits,List.map_append,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [centerEdges,List.map_map]
    apply List.pairwise_map.mpr
    refine (attach_nd _ C.distinct).imp fun {x y} h e => ?_
    have eh :
      Edge.ofDistinct x.val z.val (C.target_ne z x) = Edge.ofDistinct y.val z.val (C.target_ne z y) :=
      Sum.inl.inj e
    rcases edge_end_cases _ _ eh with k | k
    · exact h (Subtype.ext k.1)
    · exact C.target_ne z x k.1
  · rw [slotBits,List.map_map]
    apply List.pairwise_map.mpr
    refine (List.pairwise_map.mp C.independent).imp fun {a b} h e => ?_
    change (Sum.inr (a.1,z.val) : RawAddress v g) = Sum.inr (b.1,z.val) at e
    exact h (congrArg (fun p : Fin g × Fin v => p.1) (Sum.inr.inj e))
  · intro a ah d dh e
    obtain ⟨x,ax⟩ := (C.mem_center z).mp ah
    obtain ⟨q,_,aq⟩ := (C.mem_slot z).mp dh
    cases ax.symm.trans (e.trans aq)

theorem slab_length : C.slab.length ≤ v := by
  unfold slab
  rw [List.length_map,List.length_attach]
  unfold targets Hall.without
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)

theorem bits_length (z : C.Target) : (C.bits z).length = C.centers.length+C.flags.length := by
  simp [bits,centerEdges,slotBits]

theorem slab_reads (a : RawAddress v g) : (C.slab.filter fun t => t.inspects a).length ≤ 1 := by
  rw [slab,List.filter_map,List.length_map]
  refine singleton_count_by_unique _ (attach_nd _ (Hall.without_nodup (List.nodup_finRange _))) _ ?_
  intro x y _ _ a1 a2
  exact C.isolated x y (TestTerm.inspects_iff.mp a1) (TestTerm.inspects_iff.mp a2)

theorem term_mean (p : Rat) (s : Fin g → Rat) (z : C.Target) :
    expectation (rawLaw p s) (rawAddresses v g) ((C.term z).score) =
      (v:Rat)⁻¹ * (p^C.centers.length * (C.flags.map (fun q => prescribedWeight (s q.1) (some q.2))).prod) := by
  change expectation _ _ (fun ω => (v:Rat)⁻¹ * indicator (takes (C.bits z) ω)) = _
  rw [exp_scale,joint_event (rawLaw p s) (rawAddresses v g) (C.bits z)
    (TerminalMoments.allAddr_nd _ _) (C.bits_distinct z) (C.bits_sub z)]
  rw [bits,prod_map_append,centerEdges,slotBits]
  have f {α : Type} (W : List α) : (W.map (fun _ => p)).prod = p^W.length := by
    induction W with
    | nil => simp
    | cons a W ih => simp [ih,Rat.pow_succ,Rat.mul_comm]
  simp only [List.map_map,Function.comp_def,rawLaw]
  have e : (List.map (fun x : {x // x ∈ C.centers} => prescribedWeight p (some true))
      C.centers.attach).prod = p^C.centers.length := by
    change (C.centers.attach.map (fun _ => p)).prod = _
    rw [f,List.length_attach]
  rw [e]

end RawStar
end BHPT.PathCase
