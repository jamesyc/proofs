module
public import BHPT.AtomDecompRelabel
public import BHPT.AtomResourceFibres
public import BHPT.AtomBackupDegree

@[expose] public section

namespace BHPT.AtomPrep.OriginalAtom
variable {T : Tree} {K v g : Nat} (A : OriginalAtom T K)

def embed : Edge.Embedding (A.free.length + A.fixed.length) T.order where
  toFun := Fin.addCases A.free.get A.fixed.get
  injective := by
    intro x y
    refine Fin.addCases ?_ ?_ x <;> intro i <;> refine Fin.addCases ?_ ?_ y <;> intro j e <;>
      simp only [Fin.addCases_left,Fin.addCases_right] at e
    · exact congrArg _ (Decomp.get_inj A.freeDistinct e)
    · exact False.elim (A.fresh _ (List.get_mem _ i) (e.symm ▸ A.fixed.get_mem j))
    · exact False.elim (A.fresh _ (List.get_mem _ j) (e ▸ A.fixed.get_mem i))
    · exact congrArg _ (Decomp.get_inj A.fixedDistinct e)

@[simp] theorem free_at (i) :
    A.embed.toFun (Fin.castAdd A.fixed.length i) = A.free.get i := by simp [embed]

@[simp] theorem fixed_at (i) :
    A.embed.toFun (Fin.natAdd A.free.length i) = A.fixed.get i := by simp [embed]

theorem child_exists (i : Fin A.fixed.length) :
    ∃ j : Fin A.free.length, T.graph.Adj (A.fixed.get i) (A.free.get j) := by
  obtain ⟨x,m,a⟩ := A.contact _ (List.get_mem _ i)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨j,a⟩

noncomputable def child (i) := Classical.choose (A.child_exists i)

theorem child_adj (i) : T.graph.Adj (A.fixed.get i) (A.free.get (A.child i)) :=
  Classical.choose_spec (A.child_exists i)

theorem child_exact (i) {x} (m : x∈A.free) (e : T.graph.Adj (A.fixed.get i) x) :
    A.free.get (A.child i)=x :=
  A.single _ (A.fixed.get_mem i) _ (A.free.get_mem _) _ m (A.child_adj i) e

noncomputable def ports :=
  (List.finRange A.fixed.length).map fun i => (i,A.child i)

theorem ports_nd : A.ports.Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (congrArg Prod.fst eq)))

theorem ports_small : A.ports.length≤2 := by simpa [ports] using A.boundary

noncomputable abbrev graph := atomTreeGraph A.tree A.ports A.ports_nd

noncomputable def template (i : Fin g) (before : Fin T.order→Fin v)
    (slotOK : Fin v→Bool) (edgeOK : Edge v→Bool) : AtomTemplate v g :=
  atomTemplateOfTree i A.tree A.ports A.ports_nd A.ports_small
    (fun q => before (A.fixed.get q)) slotOK edgeOK

theorem template_free_incident (i : Fin g) (before : Fin T.order→Fin v)
    (slotOK : Fin v→Bool) (edgeOK : Edge v→Bool) :
    (A.template i before slotOK edgeOK).freeIncident :=
  atom_tree_free_incident _ _ _ _ _ _ _ _ _

theorem template_internal {x y : Fin A.free.length} (h : A.localGraph.Adj x y) :
    A.graph.Adj (Fin.castAdd A.fixed.length x) (Fin.castAdd A.fixed.length y) := by
  obtain ⟨e,m,p⟩ := h
  refine ⟨Edge.map (freeLocalEmbedding _ _) e,
    List.mem_append_left _ (List.mem_map.mpr ⟨e,m,rfl⟩),?_⟩
  unfold Edge.map Edge.ofDistinct
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split <;> exact
    (by first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩)

theorem template_boundary (i : Fin A.fixed.length) :
    A.graph.Adj (Fin.castAdd A.fixed.length (A.child i)) (Fin.natAdd A.free.length i) := by
  have m : (i,A.child i)∈A.ports := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  exact ⟨attachmentEdge (i,A.child i),
    List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩),.inl ⟨rfl,rfl⟩⟩

theorem lift_local {x y : Fin T.order} (f : x∈A.free)
    (m : y∈A.free ∨ y∈A.fixed) (ad : T.graph.Adj x y) :
    ∃ i j, A.embed.toFun i=x ∧ A.embed.toFun j=y ∧ A.graph.Adj i j := by
  rcases m with l|r
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp f
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp l
    exact ⟨_,_,A.free_at i,A.free_at j,A.template_internal (A.local_adj.mpr ad)⟩
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp r
    exact ⟨_,_,(A.free_at _).trans (A.child_exact i f (T.graph.adj_symm ad)),
      A.fixed_at i,A.template_boundary i⟩

theorem mapped_edge {e : Edge T.order} {i j}
    (ad : A.graph.Adj i j) (l : A.embed.toFun i=e.low) (h : A.embed.toFun j=e.high) :
    ∃ f∈A.graph.edges,Edge.map A.embed f=e := by
  obtain ⟨f,m,p⟩ := ad
  refine ⟨f,m,Subtype.ext ?_⟩
  unfold Edge.map
  rw [Leaf.name_ofDistinct]
  have lt : e.low.val<e.high.val := e.property
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · erw [l,h]
    exact ite_eq_left (Nat.le_of_lt lt)
  · erw [l,h]
    exact ite_eq_right (Nat.not_le_of_lt lt)

theorem original {f} (m : f∈A.graph.edges) :
    Edge.map A.embed f ∈ T.graph.edges := by
  apply T.graph.mem_edge_of_adj
  rcases List.mem_append.mp m with l|r
  · obtain ⟨e,h,rfl⟩ := List.mem_map.mp l
    have adj := (A.local_adj (x:=e.low) (y:=e.high)).mp ⟨e,h,.inl ⟨rfl,rfl⟩⟩
    unfold Edge.map Edge.ofDistinct
    split <;>
      change T.graph.Adj (A.embed.toFun (Fin.castAdd _ _)) (A.embed.toFun (Fin.castAdd _ _)) <;>
      erw [A.free_at,A.free_at]
    · exact adj
    · exact T.graph.adj_symm adj
  · obtain ⟨t,m2,rfl⟩ := List.mem_map.mp r
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m2
    change T.graph.Adj (A.embed.toFun (Fin.castAdd _ _)) (A.embed.toFun (Fin.natAdd _ _))
    rw [A.free_at,A.fixed_at]
    exact T.graph.adj_symm (A.child_adj i)

end BHPT.AtomPrep.OriginalAtom
