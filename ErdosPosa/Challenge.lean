module
public import Std

/-!
# Polynomial dependence in the Erdős–Pósa bound

Theorem 1.1 of the revised manuscript bounds the number of vertices needed
to meet every minor model of a nonempty planar pattern. The host is an
enumerated finite region of an arbitrary simple undirected graph.

The three inputs are grid universality, the ninth-power excluded-grid
estimate, and the piercing bound for subgraphs with few components.
The excluded-grid coefficients B and p are fixed before choosing the
absolute constant for the conclusion.
-/

@[expose] public section
namespace ErdosPosa

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬adj v v

/-- A vertex set on which the host graph is restricted. -/
abbrev Region (V : Type) := V → Prop

/-- The full vertex set of a graph. -/
def allVertices {V : Type} : Region V := fun _ => True

/-- The vertices of a region outside the listed set. -/
def minusList {V : Type} (R : Region V) (L : List V) : Region V :=
  fun v => R v ∧ v ∉ L

/-- Reachability by a finite walk staying inside the given vertex set. -/
inductive Reach {V : Type} (G : Graph V) (R : Region V) (u : V) : V → Prop
  | refl (hu : R u) : Reach G R u u
  | step {v w} : Reach G R u v → G.adj v w → R w → Reach G R u w

/-- Every pair of vertices is joined by a walk. -/
def Connected {V : Type} (G : Graph V) : Prop :=
  ∀ u v, Reach G allVertices u v

/-- An H-minor model in G given by nonempty, disjoint, connected branch sets.
Every edge of H is realized by an edge between the corresponding branch sets. -/
structure Model {V P : Type} (H : Graph P) (G : Graph V) where
  branch : P → Region V
  inhabit : ∀ i, ∃ v, branch i v
  disjoint : ∀ {i j v}, branch i v → branch j v → i = j
  connected : ∀ i u v, branch i u → branch i v → Reach G (branch i) u v
  edges : ∀ {i j}, H.adj i j → ∃ u v, branch i u ∧ branch j v ∧ G.adj u v

/-- The union of all branch sets of a minor model. -/
def Model.support {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) : Region V := fun v => ∃ i, M.branch i v

/-- Every branch set of the model stays inside the region. -/
def Model.In {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (R : Region V) : Prop := ∀ ⦃v⦄, M.support v → R v

/-- The graph induced on the region contains an H-minor model. -/
def HasModel {V P : Type} (H : Graph P) (G : Graph V) (R : Region V) : Prop :=
  ∃ M : Model H G, M.In R

/-- A family of q minor models in the region whose supports are pairwise disjoint. -/
structure Packing {V P : Type} (H : Graph P) (G : Graph V)
    (R : Region V) (q : Nat) where
  model : Fin q → Model H G
  within : ∀ i, (model i).In R
  disjoint : ∀ {i j v}, (model i).support v → (model j).support v → i = j

/-- The listed vertices meet the support of every H-minor model in the region. -/
def Cover {V P : Type} (H : Graph P) (G : Graph V) (R : Region V) (Z : List V) : Prop :=
  ¬HasModel H G (minusList R Z)

/-- An integer budget for the binary logarithm of k+1. -/
def logBudget (k : Nat) : Nat := Nat.log2 (k+1) + 1

/-- Two coordinates differ by one. -/
def Consecutive {s : Nat} (a b : Fin s) : Prop :=
  a.val+1 = b.val ∨ b.val+1 = a.val

/-- The grid side used for an h-vertex planar pattern. -/
def gridSide (h : Nat) : Nat := 2*h+1

/-- The maximum bag size supplied by the ninth-power excluded-grid hypothesis. -/
def NinthGridSize (B p g : Nat) := B*(g+1)^9*(logBudget g)^p

namespace Paper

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

/-- For each nonempty planar h-vertex pattern, a finite host region without
a packing of size k+1 has a cover of size at most C h^127 k times the floor of
the binary logarithm of k+1. The constant C is uniform over the pattern, host,
and packing parameter. The proof placeholder is intentional. -/
theorem cover_bound {B p : Nat} (hB : 0 < B)
    (rst : GridUniversality) (gridBound : NinthExcludedGridBound B p)
    (alon : AlonBound) :
    ∃ C : Nat, 0 < C ∧
      ∀ (h : Nat) (H : Graph (Fin h)), 0 < h → GridPlanar H →
        ∀ (V : Type) (G : Graph V) (R : Region V) (enum : List V),
        (∀ v, R v → v ∈ enum) → ∀ k : Nat, ¬Nonempty (Packing H G R (k+1)) →
        ∃ Z : List V, Z.length ≤ C*h^127*k*(k+1).log2 ∧ Cover H G R Z := by
  sorry

end Paper
end ErdosPosa
