module
public import ErdosPosa.Revised

/-!
# Statement for independent comparison

The standalone definitions spell out the square grid and the tree
decomposition with explicit proof terms. The adapter preserves the grid
adjacency and copies each decomposition field while applying the original
theorem.
-/

@[expose] public section
namespace ErdosPosa.Paper

/-- The square grid of side s, with horizontal and vertical unit edges. -/
def grid (s : Nat) : Graph (Fin s × Fin s) where
  adj a b := (a.1 = b.1 ∧ Consecutive a.2 b.2) ∨ (a.2 = b.2 ∧ Consecutive a.1 b.1)
  symm := fun h => h.elim (fun ⟨he,hd⟩ => Or.inl ⟨he.symm,hd.symm⟩)
    (fun ⟨he,hd⟩ => Or.inr ⟨he.symm,hd.symm⟩)
  loopless := fun _ h => h.elim
    (fun e => e.2.elim (Nat.succ_ne_self _) (Nat.succ_ne_self _))
    (fun e => e.2.elim (Nat.succ_ne_self _) (Nat.succ_ne_self _))

/-- Characterization of finite planar graphs by minor containment in a
square grid. The bounded-size grid assertion below is the RST input. -/
def GridPlanar {P : Type} (H : Graph P) : Prop :=
  ∃ s : Nat, Nonempty (Model H (grid s))

/-- The Robertson–Seymour–Thomas input in bounded-grid form. A nonempty planar
h-vertex pattern is a minor of a square grid of side 2h+1. -/
def GridUniversality : Prop :=
  ∀ h (H : Graph (Fin h)), 0 < h → GridPlanar H → Nonempty (Model H (grid (gridSide h)))

/-- A finite width decomposition. A tree is specified as a connected graph
in which deleting any edge destroys reachability between its endpoints. -/
structure TreeDecomposition {V : Type} (G : Graph V) (R : Region V) (w : Nat) where
  order : Nat
  tree : Graph (Fin (order+1))
  connected : Connected tree
  acyclic : ∀ {i j}, tree.adj i j →
    ¬Reach ({ adj := fun u v => tree.adj u v ∧ ¬((u=i ∧ v=j) ∨ (u=j ∧ v=i))
              symm := fun h => ⟨tree.symm h.1, fun hv =>
                h.2 (hv.elim (fun e => Or.inr ⟨e.2,e.1⟩)
                  (fun e => Or.inl ⟨e.2,e.1⟩))⟩
              loopless := fun _ h => tree.loopless _ h.1 } : Graph (Fin (order+1)))
      allVertices i j
  bag : Fin (order+1) → List V
  bound : ∀ i, (bag i).length ≤ w
  covers : ∀ ⦃v⦄, R v → ∃ i, v ∈ bag i
  edge_covered : ∀ ⦃u v⦄, R u → R v → G.adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  trace : ∀ v i j, v ∈ bag i → v ∈ bag j → Reach tree (fun d => v ∈ bag d) i j

/-- Alon's subgraph-piercing theorem specialized to supports of minor models.
A support of an h-vertex pattern has at most h connected components. -/
def AlonBound : Prop :=
  ∀ (h : Nat) (H : Graph (Fin h)) (V : Type) (G : Graph V) (R : Region V)
    (L : List V) (w k : Nat), (∀ v, R v → v ∈ L) →
      TreeDecomposition G R w → ¬Nonempty (Packing H G R (k+1)) →
      ∃ Z : List V, Z.length ≤ 2*w*h^2*k ∧ Cover H G R Z

/-- Chuzhoy–Tan's published ninth-power excluded-grid estimate, in the
integer form used by the revised paper. The shift by one in the side
length and the rounded-up logarithm accommodate absolute factors. -/
def NinthExcludedGridBound (B p : Nat) : Prop :=
  ∀ (s : Nat) (V : Type) (G : Graph V) (R : Region V) (L : List V),
    2 ≤ s → (∀ v, R v → v ∈ L) → ¬HasModel (grid s) G R →
      Nonempty (TreeDecomposition G R (NinthGridSize B p s))

theorem cover_bound {B p : Nat} (hB : 0 < B)
    (rst : GridUniversality) (gridBound : NinthExcludedGridBound B p)
    (alon : AlonBound) :
    ∃ C : Nat, 0 < C ∧
      ∀ (h : Nat) (H : Graph (Fin h)), 0 < h → GridPlanar H →
        ∀ (V : Type) (G : Graph V) (R : Region V) (enum : List V),
        (∀ v, R v → v ∈ enum) → ∀ k : Nat, ¬Nonempty (Packing H G R (k+1)) →
        ∃ Z : List V, Z.length ≤ C*h^127*k*(k+1).log2 ∧ Cover H G R Z :=
  ErdosPosa.erdos_posa_revised_paper_bound hB rst
    (fun s V G R L hs hEnum excluded => by
      obtain ⟨d⟩ := gridBound s V G R L hs hEnum excluded
      exact ⟨⟨d.order, d.tree, d.connected, d.acyclic, d.bag, d.bound,
        d.covers, d.edge_covered, d.trace⟩⟩)
    (fun h H V G R L w k hEnum d excluded =>
      alon h H V G R L w k hEnum
        ⟨d.order, d.tree, d.connected, d.acyclic, d.bag, d.bound,
          d.covers, d.edge_covered, d.trace⟩ excluded)

end ErdosPosa.Paper
