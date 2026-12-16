module
public import ErdosPosa.Reduction

@[expose] public section
namespace ErdosPosa

noncomputable def Model.branchOf {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (v : V) : Option P := by
  classical
  exact if hv : M.support v then some (Classical.choose hv) else none

theorem Model.branchOf_spec {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) {v : V} {i : P} : M.branchOf v = some i ↔ M.branch i v := by
  classical
  unfold Model.branchOf
  split
  · rename_i h
    constructor
    · intro hs
      have hi : Classical.choose h = i := Option.some.inj hs
      exact hi ▸ Classical.choose_spec h
    · intro hi
      congr
      exact M.disjoint (Classical.choose_spec h) hi
  · rename_i h
    constructor
    · simp
    · intro hi
      exact False.elim (h ⟨i,hi⟩)

/-- Project a host bag to the pattern by identifying all its vertices
that belong to a single branch set. Retaining duplicates keeps the proof
of the size bound immediate. -/
noncomputable def Model.projectBag {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (B : List V) : List P :=
  B.filterMap M.branchOf

theorem Model.mem_projectBag {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) {i : P} {B : List V} :
    i ∈ M.projectBag B ↔ ∃ v ∈ B, M.branch i v := by
  simp only [Model.projectBag,List.mem_filterMap,M.branchOf_spec]

theorem TreeDecomposition.projectTrace {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {w : Nat} (D : TreeDecomposition G R w) (M : Model H G)
    (hM : M.In R) {i : P} {x y : V} (p : Reach G (M.branch i) x y)
    {a b : Fin (D.order+1)} (ha : x ∈ D.bag a) (hb : y ∈ D.bag b) :
    Reach D.tree (fun j => i ∈ M.projectBag (D.bag j)) a b := by
  induction p generalizing b with
  | refl hx =>
    exact (D.trace x a b ha hb).mono (fun {_} hB => M.mem_projectBag.mpr ⟨x,hB,hx⟩)
  | @step u v p he hv ih =>
    obtain ⟨j,hu,hv'⟩ := D.edge_covered (hM ⟨i,p.target⟩) (hM ⟨i,hv⟩) he
    exact (ih hu).trans
      ((D.trace v j b hv' hb).mono (fun {_} hB => M.mem_projectBag.mpr ⟨v,hB,hv⟩))

/-- Treewidth is monotone under branch-set minors, with exactly the same
bag-size bound. This works for an induced host given by a region. -/
noncomputable def TreeDecomposition.minor {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {w : Nat} (D : TreeDecomposition G R w) (M : Model H G) (hM : M.In R) :
    TreeDecomposition H allVertices w where
  order := D.order
  tree := D.tree
  connected := D.connected
  acyclic := D.acyclic
  bag j := M.projectBag (D.bag j)
  bound := fun j => Nat.le_trans (List.length_filterMap_le M.branchOf (D.bag j)) (D.bound j)
  covers := by
    intro i _
    obtain ⟨x,hx⟩ := M.inhabit i
    obtain ⟨j,hj⟩ := D.covers (hM ⟨i,hx⟩)
    exact ⟨j,M.mem_projectBag.mpr ⟨x,hj,hx⟩⟩
  edge_covered := by
    intro i j _ _ he
    obtain ⟨x,y,hx,hy,h⟩ := M.edges he
    obtain ⟨u,hu,hv⟩ := D.edge_covered (hM ⟨i,hx⟩) (hM ⟨j,hy⟩) h
    exact ⟨u,M.mem_projectBag.mpr ⟨x,hu,hx⟩,M.mem_projectBag.mpr ⟨y,hv,hy⟩⟩
  trace := by
    intro i a b ha hb
    obtain ⟨x,hxa,hxb⟩ := M.mem_projectBag.mp ha
    obtain ⟨y,hya,hyb⟩ := M.mem_projectBag.mp hb
    exact D.projectTrace M hM (M.connected i x y hxb hyb) hxa hya

end ErdosPosa
