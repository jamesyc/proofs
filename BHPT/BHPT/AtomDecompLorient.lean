module
public import BHPT.AtomDecompLsort

@[expose] public section

/-! The reversed list is a native tree template: no duplicated root
edge, and every actual internal edge is an ascending parent edge. -/
namespace BHPT.AtomPrep.OriginalAtom
variable {T : Tree} {K v g : Nat} (A : OriginalAtom T K)

theorem internal_pair {x y : Fin A.free.length}
    (h : A.graph.Adj (Fin.castAdd A.fixed.length x) (Fin.castAdd A.fixed.length y)) :
    A.localGraph.Adj x y := by
  obtain ⟨e,m,d⟩ := h
  rcases List.mem_append.mp m with l|r
  · obtain ⟨f,live,rfl⟩ := List.mem_map.mp l
    refine ⟨f,live,?_⟩
    have lt : ((freeLocalEmbedding A.tree.order A.fixed.length).toFun f.low).val <
        ((freeLocalEmbedding A.tree.order A.fixed.length).toFun f.high).val := f.property
    unfold Edge.map Edge.ofDistinct at d
    rw [dite_eq_left lt] at d
    rcases d with ⟨b,c⟩|⟨b,c⟩
    · exact .inl ⟨Fin.ext (congrArg (fun t : Fin (A.tree.order+A.fixed.length) => t.val) b),Fin.ext (congrArg (fun t : Fin (A.tree.order+A.fixed.length) => t.val) c)⟩
    · exact .inr ⟨Fin.ext (congrArg (fun t : Fin (A.tree.order+A.fixed.length) => t.val) b),Fin.ext (congrArg (fun t : Fin (A.tree.order+A.fixed.length) => t.val) c)⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp r
    have q := attached_high f
    rcases d with ⟨_,e⟩|⟨e,_⟩
    · rw [←e] at q
      exact False.elim (Nat.not_lt_of_ge q y.isLt)
    · rw [←e] at q
      exact False.elim (Nat.not_lt_of_ge q x.isLt)

theorem internal_ends {e} (m : e∈A.graph.edges) (h : e.high.val<A.free.length) :
    ∃ x y : Fin A.free.length, A.localGraph.Adj x y ∧ x.val=e.low.val ∧ y.val=e.high.val := by
  let x : Fin A.free.length := ⟨e.low.val,Nat.lt_trans e.property h⟩
  let y : Fin A.free.length := ⟨e.high.val,h⟩
  exact ⟨x,y,A.internal_pair ⟨e,m,.inl ⟨rfl,rfl⟩⟩,rfl,rfl⟩

theorem port_edge (i : Fin A.fixed.length) :
    attachmentEdge (i,A.child i)∈A.graph.edges :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(i,A.child i),
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩)

theorem edge_from_port (i : Fin A.fixed.length) {e} (m : e∈A.graph.edges)
    (h : e.high.val=A.free.length+i.val) : e=attachmentEdge (i,A.child i) := by
  rcases List.mem_append.mp m with l|r
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp l
    have u := internal_high (a:=A.fixed.length) f
    rw [h] at u
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right A.free.length i.val) u)
  · obtain ⟨t,b,rfl⟩ := List.mem_map.mp r
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    have eq : j=i := Fin.ext (Nat.add_left_cancel h)
    subst j
    rfl

namespace Origin
variable {A} (R : A.Origin)

noncomputable def parent (x : Nat) : Nat :=
  if h : x+1<R.sorted.free.length then
    (Classical.choose (R.next (x:=⟨x,Nat.lt_of_succ_lt h⟩) h)).val
  else x

theorem upward (x : Nat) (h : x+1<R.sorted.free.length) :
    ∃ p : Fin R.sorted.free.length,
      R.sorted.localGraph.Adj ⟨x,Nat.lt_of_succ_lt h⟩ p ∧ x<p.val ∧ p.val=R.parent x := by
  rw [parent,dite_eq_left h]
  have q := Classical.choose_spec (R.next (x:=⟨x,Nat.lt_of_succ_lt h⟩) h)
  exact ⟨_,q.1,q.2,rfl⟩

theorem parent_order (x : Nat) (h : x+1<R.sorted.free.length) :
    x<R.parent x ∧ R.parent x<R.sorted.free.length := by
  obtain ⟨p,_,m,e⟩ := R.upward x h
  rw [←e]
  exact ⟨m,p.isLt⟩

theorem to_parent {x y} (a : R.sorted.localGraph.Adj x y) (h : x.val<y.val) :
    y.val=R.parent x.val := by
  obtain ⟨p,adj,less,eq⟩ := R.upward x.val (Nat.lt_of_le_of_lt h y.isLt)
  exact (congrArg Fin.val (R.toward_unique a adj h less)).trans eq

theorem to_parent_edge (e) (m : e∈R.sorted.graph.edges)
    (h : e.high.val<R.sorted.free.length) : e.high.val=R.parent e.low.val := by
  obtain ⟨x,y,a,p,q⟩ := R.sorted.internal_ends m h
  have xy : x.val<y.val := by rw [p,q]; exact e.property
  rw [←q,←p]
  exact R.to_parent a xy

theorem from_child (x : Nat) (h : x+1<R.sorted.free.length) :
    ∃ e∈R.sorted.graph.edges, e.low.val=x ∧ e.high.val=R.parent x := by
  obtain ⟨p,a,lt,eq⟩ := R.upward x h
  obtain ⟨e,m,d⟩ := R.sorted.template_internal a
  refine ⟨e,m,?_⟩
  rcases d with ⟨k,j⟩|⟨k,j⟩
  · exact ⟨congrArg Fin.val k.symm,(congrArg Fin.val j.symm).trans eq⟩
  · have e : e.low.val<e.high.val := e.property
    rw [←k,←j] at e
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt lt) e)

theorem root_attached (e) (m : e∈R.sorted.graph.edges)
    (h : e.high.val=R.sorted.free.length+R.primary) : e.low.val+1=R.sorted.free.length := by
  have b : R.primary<A.fixed.length := Nat.lt_of_add_lt_add_left (h ▸ e.high.isLt :
    R.sorted.free.length+R.primary<R.sorted.free.length+A.fixed.length)
  rw [R.sorted.edge_from_port ⟨R.primary,b⟩ m h]
  exact R.root_child b

noncomputable def rooted (i : Fin g) (before : Fin T.order→Fin v)
    (slotOK : Fin v→Bool) (edgeOK : Edge v→Bool) :
    RootedBulk (R.sorted.template i before slotOK edgeOK) where
  parent := R.parent
  order := R.parent_order
  internal := R.to_parent_edge
  parentEdge := R.from_child
  primary := R.primary
  index := R.index
  root := R.root_attached
  attachment p := ⟨_,R.sorted.port_edge p,rfl,fun _ m h => R.sorted.edge_from_port p m h⟩

end Origin
end BHPT.AtomPrep.OriginalAtom
