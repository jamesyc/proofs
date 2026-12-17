module
public import BHPT.AtomDecompBoundary

@[expose] public section

/-! Exact occurrence bookkeeping on the original family. Prior, job
and terminal edges form a disjoint permutation of the original edge
list, even before a single ordinary job is matched. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Nibble

variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)

def tips : List (Site F) := (List.finRange g).flatMap fun i =>
  (D i).terminal.map (Sigma.mk i)

theorem mem_tips {i x} : (⟨i,x⟩ : Site F)∈D.tips ↔ x∈(D i).terminal := by
  constructor
  · intro m
    obtain ⟨j,_,n⟩ := List.mem_flatMap.mp m
    obtain ⟨y,h,e⟩ := List.mem_map.mp n
    cases e
    exact h
  · intro m
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,m,rfl⟩⟩

theorem tips_distinct (sound : D.Sound) : D.tips.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun x y ne e => by cases e; exact ne rfl)
      (sound i).terminalsDistinct
  · exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

def tipEdge (sound : D.Sound) (t : {s // s∈D.tips}) : Leaf.Occurrence F :=
  ⟨t.val.1,Edge.ofDistinct t.val.2 ((D t.val.1).parent t.val.2)
    (Graph.adj_ne ((sound t.val.1).parentEdge _ (D.mem_tips.mp t.property)))⟩

def drops (sound : D.Sound) := D.tips.attach.map (D.tipEdge sound)

def Lost (o : Leaf.Occurrence F) : Prop :=
  o.2.low∈(D o.1).terminal ∨ o.2.high∈(D o.1).terminal

theorem drops_distinct (sound : D.Sound) : (D.drops sound).Nodup := by
  apply List.pairwise_map.mpr
  refine (Decomp.attach_nd (D.tips_distinct sound)).imp ?_
  rintro ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩ ne eq
  apply ne
  apply Subtype.ext
  have ij : i=j := congrArg Sigma.fst eq
  subst j
  have ev := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj eq).2)
  unfold tipEdge at ev
  simp only [Leaf.name_ofDistinct] at ev
  rcases Leaf.sorted_name_inj ev with e|e
  · exact congrArg (Sigma.mk (β:=fun j => Fin (F j).order) i) e.1
  · have act := (sound i).parentActive y (D.mem_tips.mp b)
    have hx : x∈(D i).terminal := D.mem_tips.mp a
    exact False.elim (act (e.1 ▸ hx))

theorem drop_mem {sound : D.Sound} {o} (h : o∈D.drops sound) :
    o∈Leaf.occurrences F ∧ D.Lost o := by
  obtain ⟨⟨⟨i,x⟩,m⟩,_,rfl⟩ := List.mem_map.mp h
  have a := D.mem_tips.mp m
  constructor
  · exact Leaf.occurs_iff.mpr ((F i).graph.mem_edge_of_adj
      (Graph.adj_ne ((sound i).parentEdge _ a)) ((sound i).parentEdge _ a))
  · let e := Edge.ofDistinct x ((D i).parent x) (Graph.adj_ne ((sound i).parentEdge _ a))
    change e.low ∈ (D i).terminal ∨ e.high ∈ (D i).terminal
    unfold e Edge.ofDistinct
    split
    · exact .inl a
    · exact .inr a

theorem mem_drop (sound : D.Sound) {o} (m : o∈Leaf.occurrences F) (h : D.Lost o) :
    o∈D.drops sound := by
  obtain ⟨i,e⟩ := o
  have r : (F i).graph.Adj e.low e.high :=
    ⟨e,Leaf.occurs_iff.mp m,.inl ⟨rfl,rfl⟩⟩
  have lt : e.low.val<e.high.val := e.property
  rcases h with a|b
  · refine List.mem_map.mpr ⟨⟨⟨i,e.low⟩,D.mem_tips.mpr a⟩,List.mem_attach _ _,?_⟩
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    rw [Leaf.name_ofDistinct,←(sound i).parentOnly e.low a e.high r]
    exact ite_eq_left (Nat.le_of_lt lt)
  · refine List.mem_map.mpr ⟨⟨⟨i,e.high⟩,D.mem_tips.mpr b⟩,List.mem_attach _ _,?_⟩
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    rw [Leaf.name_ofDistinct,←(sound i).parentOnly e.high b e.low ((F i).graph.adj_symm r)]
    exact ite_eq_right (Nat.not_le_of_lt lt)

theorem prior_live (sound : D.Sound) {o} (m : D.Prior o) : ¬D.Lost o :=
  fun l => l.elim (fun a => (sound _).terminalFree _ a m.2.1)
    (fun b => (sound _).terminalFree _ b m.2.2)

namespace Installed
variable {D} (I : D.Installed v)

def At (a : Fin D.jobs.length) (s : Site F) : Prop :=
  ∃ u : Fin (I.templates a).free,I.phase s.1 s.2=.ordinary a u

def Head (o : Leaf.Occurrence F) : Site F := ⟨o.1,o.2.low⟩
def Tail (o : Leaf.Occurrence F) : Site F := ⟨o.1,o.2.high⟩

def Present (a : Fin D.jobs.length) (s : Site F) : Prop :=
  I.phase s.1 s.2=.old ∨ I.At a s

structure Carries (a : Fin D.jobs.length) (o : Leaf.Occurrence F) : Prop where
  l : I.Present a (Head o)
  r : I.Present a (Tail o)
  free : I.At a (Head o) ∨ I.At a (Tail o)

abbrev localID (a : Fin D.jobs.length) (u : Fin ((I.templates a).free+(I.templates a).fixed)) :
    Site F := ⟨(D.job a).1,(D.job a).2.embed.toFun u⟩

theorem present_id (a) (u) : I.Present a (I.localID a u) := by
  refine Fin.addCases ?_ ?_ u
  · intro t
    exact .inr ⟨t,I.payment.freeRole _ _⟩
  · intro t
    exact .inl (I.payment.anchorRole _ _)

theorem free_id {a u} (l : u.val<(I.templates a).free) :
    I.At a (I.localID a u) := by
  let t : Fin (I.templates a).free := ⟨u.val,l⟩
  have eq : u=Fin.castAdd (I.templates a).fixed t := Fin.ext rfl
  rw [eq]
  exact ⟨t,I.payment.freeRole _ _⟩

theorem carrier {a} {e} (h : e∈(I.templates a).graph.edges) :
    I.Carries a (I.payment.source a e) := by
  have l := I.present_id a e.low
  have r := I.present_id a e.high
  have side : I.At a (I.localID a e.low) ∨ I.At a (I.localID a e.high) :=
    (I.incident a e h).imp I.free_id I.free_id
  unfold OrdinaryEdgeLayout.source Edge.map Edge.ofDistinct
  split
  · exact ⟨l,r,side⟩
  · exact ⟨r,l,side.symm⟩

theorem at_unique {a b s} (u : I.At a s) (w : I.Present b s) : a=b := by
  obtain ⟨r,k⟩ := u
  rcases w with h|⟨p,h⟩
  · rw [h] at k; contradiction
  · exact (AtomVertexPhase.ordinary.inj (k.symm.trans h)).1

theorem unique_carrier {a b o} (u : I.Carries a o) (w : I.Carries b o) : a=b :=
  u.free.elim (fun f => I.at_unique f w.l) (fun f => I.at_unique f w.r)

theorem present_active {a s} (h : I.Present a s) : s.2∉(D s.1).terminal := by
  apply I.active_iff.mp
  rcases h with h|⟨r,h⟩ <;> rw [h] <;> rfl

theorem carrier_live {a o} (u : I.Carries a o) : ¬D.Lost o :=
  fun d => d.elim (I.present_active u.l) (I.present_active u.r)

theorem carrier_fresh {a o} (u : I.Carries a o) : ¬D.Prior o := by
  intro prior
  rcases u.free with ⟨t,h⟩|⟨t,h⟩
  · have eq : I.phase (Head o).1 (Head o).2=.old := I.old.mpr prior.2.1
    rw [eq] at h
    contradiction
  · have eq : I.phase (Tail o).1 (Tail o).2=.old := I.old.mpr prior.2.2
    rw [eq] at h
    contradiction

noncomputable def ordinaryEdges : List (Leaf.Occurrence F) :=
  (List.finRange D.jobs.length).flatMap fun a =>
    (I.templates a).graph.edges.map (I.payment.source a)

theorem ordinary_edges_distinct : I.ordinaryEdges.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    refine (I.templates a).graph.nodup.imp ?_
    intro e f ne eq
    exact ne (Leaf.map_edge_inj _ (eq_of_heq (Sigma.mk.inj eq).2))
  · refine (List.nodup_finRange _).imp ?_
    intro a b ne u m v n eq
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨f,k,rfl⟩ := List.mem_map.mp n
    exact ne (I.unique_carrier (I.carrier h) (eq.symm ▸ I.carrier k))

theorem ordinary_edge_role {o} (h : o∈I.ordinaryEdges) :
    o∈Leaf.occurrences F ∧ ¬D.Prior o ∧ ¬D.Lost o := by
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨e,k,rfl⟩ := List.mem_map.mp m
  exact ⟨I.payments_real k,I.carrier_fresh (I.carrier k),I.carrier_live (I.carrier k)⟩

theorem all_active {o} (h : o∈Leaf.occurrences F) (m : ¬D.Lost o) :
    o∈D.prior++I.ordinaryEdges := by
  have lo := I.active_iff.mpr (show o.2.low∉(D o.1).terminal from fun b => m (.inl b))
  have hi := I.active_iff.mpr (show o.2.high∉(D o.1).terminal from fun b => m (.inr b))
  rcases I.covered h lo hi with ⟨r,k,eq⟩|⟨a,e,n,eq⟩
  · obtain ⟨⟨p,s⟩,_,rfl⟩ := List.mem_map.mp k
    subst o
    exact List.mem_append_left _ s
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨e,n,eq⟩⟩)

theorem active_iff_edges {o} :
    o∈D.prior++I.ordinaryEdges ↔ o∈Leaf.occurrences F ∧ ¬D.Lost o := by
  refine ⟨?_,fun h => I.all_active h.1 h.2⟩
  intro m
  rcases List.mem_append.mp m with a|b
  · have t := D.mem_prior.mp a
    exact ⟨t.1,D.prior_live I.valid t⟩
  · have t := I.ordinary_edge_role b
    exact ⟨t.1,t.2.2⟩

theorem union_distinct : (D.prior++I.ordinaryEdges++D.drops I.valid).Nodup := by
  have old : (D.prior++I.ordinaryEdges).Nodup := List.nodup_append.mpr
    ⟨D.nd_prior,I.ordinary_edges_distinct,fun _ a _ b e =>
      (I.ordinary_edge_role b).2.1 (e ▸ D.mem_prior.mp a)⟩
  exact List.nodup_append.mpr
    ⟨old,D.drops_distinct I.valid,fun _ a _ b e =>
      (I.active_iff_edges.mp a).2 (e.symm ▸ (D.drop_mem b).2)⟩

theorem original_partition :
    (D.prior++I.ordinaryEdges++D.drops I.valid).Perm (Leaf.occurrences F) := by
  apply (List.perm_ext_iff_of_nodup I.union_distinct (Leaf.occurrences_unique F)).mpr
  intro o
  rw [List.mem_append,I.active_iff_edges]
  constructor
  · exact fun e => e.elim And.left (fun m => (D.drop_mem m).1)
  · intro h
    by_cases l : D.Lost o
    · exact .inr (D.mem_drop I.valid h l)
    · exact .inl ⟨h,l⟩

theorem original_edge_count :
    D.prior.length + Series (fun a => (I.templates a).graph.edges.length) +
      Series (fun i => (D i).terminal.length) = Series (fun i => (F i).size) := by
  have e := I.original_partition.length_eq
  rw [List.length_append,List.length_append,drops,List.length_map,List.length_attach] at e
  simpa only [ordinaryEdges,tips,Leaf.occurrences,List.length_flatMap,
    List.length_map,List.finRange,List.map_ofFn,Function.comp_def,
    Series,Tree.size] using e

end Installed
end BHPT.AtomPrep.AtomDecomposition
