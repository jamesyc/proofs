module
public import BHPT.AtomDecompLtable
public import BHPT.SmallCoreRefine

@[expose] public section

/-! A reverse-order lookup is a bijection on true local free names.
It fixes the attachment coordinates and transports all physical edges
to the same original edges, on both sides of the crop. -/
namespace BHPT.AtomPrep.OriginalAtom.Origin
open Decomp SmallCore.GuestEmbedding
variable {T : Tree} {K : Nat} {A : OriginalAtom T K} (R : A.Origin)

noncomputable def up (x : Fin A.free.length) : Fin R.sorted.free.length :=
  R.sorted.number (A.free.get x)

noncomputable def down (x : Fin R.sorted.free.length) : Fin A.free.length :=
  A.number (R.sorted.free.get x)

theorem up_true (x) : R.sorted.free.get (R.up x)=A.free.get x :=
  R.sorted.get_number (R.same.mem_iff.mpr (A.free.get_mem _))

theorem down_true (x) : A.free.get (R.down x)=R.sorted.free.get x :=
  A.get_number (R.same.mem_iff.mp (R.sorted.free.get_mem _))

theorem up_down (x) : R.up (R.down x)=x :=
  get_inj R.sorted.freeDistinct ((R.up_true _).trans (R.down_true _))

theorem down_up (x) : R.down (R.up x)=x :=
  get_inj A.freeDistinct ((R.down_true _).trans (R.up_true _))

theorem up_inj {x y} (h : R.up x=R.up y) : x=y :=
  (R.down_up x).symm.trans ((congrArg R.down h).trans (R.down_up y))

theorem down_inj {x y} (h : R.down x=R.down y) : x=y :=
  (R.up_down x).symm.trans ((congrArg R.up h).trans (R.up_down y))

theorem up_child (i : Fin A.fixed.length) : R.up (A.child i)=R.sorted.child i :=
  get_inj R.sorted.freeDistinct ((R.up_true _).trans (R.contact_eq i).symm)

theorem up_adj {x y} :
    R.sorted.localGraph.Adj (R.up x) (R.up y) ↔ A.localGraph.Adj x y := by
  rw [R.sorted.local_adj,A.local_adj,R.up_true,R.up_true]

noncomputable def point : Fin (A.free.length+A.fixed.length)→
    Fin (R.sorted.free.length+R.sorted.fixed.length) :=
  Fin.addCases (fun x => Fin.castAdd A.fixed.length (R.up x))
    (fun t => Fin.natAdd R.sorted.free.length t)

theorem free_point (x : Fin A.free.length) :
    R.point (Fin.castAdd A.fixed.length x) = Fin.castAdd R.sorted.fixed.length (R.up x) := by
  unfold point
  exact Fin.addCases_left ..

theorem fixed_point (i : Fin A.fixed.length) :
    R.point (Fin.natAdd A.free.length i) = Fin.natAdd R.sorted.free.length i := by
  unfold point
  exact Fin.addCases_right ..

theorem original_point (p) : R.sorted.embed.toFun (R.point p)=A.embed.toFun p := by
  refine Fin.addCases ?_ ?_ p
  · intro x
    rw [R.free_point,R.sorted.free_at,R.up_true,A.free_at]
  · intro i
    rw [R.fixed_point,A.fixed_at]
    exact R.sorted.fixed_at i

noncomputable def embedding :
    Edge.Embedding (A.free.length+A.fixed.length) (R.sorted.free.length+R.sorted.fixed.length) where
  toFun := R.point
  injective e := A.embed.injective ((R.original_point _).symm.trans
    ((congrArg _ e).trans (R.original_point _)))

theorem original_edge (e) :
    Edge.map R.sorted.embed (Edge.map R.embedding e)=Edge.map A.embed e := by
  rw [←map_comp]
  apply Subtype.ext
  have u := Leaf.name_ofDistinct (fun h => e.low_ne_high ((comp R.embedding R.sorted.embed).injective h))
  have z := Leaf.name_ofDistinct (fun h => e.low_ne_high (A.embed.injective h))
  refine u.trans (Eq.trans ?_ z.symm)
  exact congrArg Orientation.name (Prod.ext (R.original_point e.low) (R.original_point e.high))

theorem in_table (e : Edge (A.free.length+A.fixed.length)) (m : e∈A.graph.edges) :
    Edge.map R.embedding e∈R.sorted.graph.edges := by
  apply R.sorted.graph.mem_edge_of_adj
  by_cases h : e.high.val<A.free.length
  · obtain ⟨x,y,a,low,high⟩ := A.internal_ends m h
    have l : Fin.castAdd A.fixed.length x=e.low := Fin.ext low
    have t : Fin.castAdd A.fixed.length y=e.high := Fin.ext high
    change R.sorted.graph.Adj (R.point e.low) (R.point e.high)
    rw [←l,←t,R.free_point,R.free_point]
    exact R.sorted.template_internal (R.up_adj.mpr a)
  · have b := e.high.isLt
    let i : Fin A.fixed.length := ⟨e.high.val-A.free.length,by omega⟩
    have t : e.high.val=A.free.length+i.val := by dsimp [i]; omega
    have ez := A.edge_from_port i m t
    rw [ez]
    change R.sorted.graph.Adj (R.point (Fin.castAdd A.fixed.length (A.child i)))
      (R.point (Fin.natAdd A.free.length i))
    rw [R.free_point,R.fixed_point,R.up_child]
    exact R.sorted.template_boundary _

theorem all_internal :
    (A.graph.edges.map (Edge.map R.embedding)).Perm R.sorted.graph.edges := by
  have d : (A.graph.edges.map (Edge.map R.embedding)).Nodup :=
    List.pairwise_map.mpr (A.graph.nodup.imp fun ne e => ne (Leaf.map_edge_inj _ e))
  have eql (B : OriginalAtom T K) :
      B.graph.edges.length+1=B.free.length+B.fixed.length := by
    have h := atom_tree_graph_edges B.tree B.ports B.ports_nd
    have q : B.ports.length=B.fixed.length := by rw [ports,List.length_map,List.length_finRange]
    exact h.trans (congrArg (Nat.add B.tree.order) q)
  have s : (A.graph.edges.map (Edge.map R.embedding)).length=R.sorted.graph.edges.length := by
    erw [List.length_map]
    have h := eql R.sorted
    have q : R.sorted.free.length=A.free.length := R.same.length_eq
    change _=R.sorted.free.length+A.fixed.length at h
    have h := h.trans (congrArg (fun n => n + A.fixed.length) q)
    exact Nat.add_right_cancel ((eql A).trans h.symm)
  have sub : A.graph.edges.map (Edge.map R.embedding) ⊆ R.sorted.graph.edges := by
    intro e m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact R.in_table _ h
  apply (List.perm_ext_iff_of_nodup d R.sorted.graph.nodup).mpr
  intro e
  refine ⟨fun t => sub t,?_⟩
  intro a
  apply Classical.byContradiction
  intro bad
  have en := (List.nodup_cons.mpr ⟨bad,d⟩).length_le_of_subset
    (l₂:=R.sorted.graph.edges) (List.cons_subset.mpr ⟨a,sub⟩)
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ s.symm)) en)

end BHPT.AtomPrep.OriginalAtom.Origin
