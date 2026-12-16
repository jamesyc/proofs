module
public import Pivot.MultiGraph
public import Pivot.Chain.Assembly
public import Pivot.Chain.FullClock
public import Pivot.Local.OneClock
public import Pivot.Local.Parity
public import Pivot.Local

/-!
# Pivot Gray codes for spanning trees

The clockwise constructions of §§6–10 discharge Proposition 4.1;
then §§3–5 give Theorem 1.2. Promotion (§1.2) gives Theorem 1.1.
For a single root we identify parent maps with undirected edge sets.
The multigraph versions retain the chosen copy of each parent edge.
-/
@[expose] public section
namespace Pivot

/-- Theorem 1.2. Every full line, including arbitrary additional arcs,
has a listing from the all-left to the all-right state. -/
theorem lineTheorem : LineTheorem :=
  line_from_clocks Line.fullClock Line.oneClock

variable {n : Nat}

/-- A fixed-root orientation exists and is unique precisely for the
minimal connected spanning subgraphs. -/
theorem Graph.orientation_iff (G : Graph n) (r : Fin n)
    (T : Fin n → Fin n → Prop) :
    G.SpanningTree T ↔ ∃ f, G.Forest (· = r) f ∧ Graph.Edges f = T ∧
      ∀ g, G.Forest (· = r) g → Graph.Edges g = T → g = f := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := Graph.represents r h
    exact ⟨f,hf,rfl,fun g hg eq => hg.rigid hf (fun _ _ e => eq ▸ e)⟩
  · rintro ⟨f,hf,rfl,_⟩
    exact Graph.minimalForest hf

/-- §1.2. Every nonempty prescribed set of roots in a connected graph has
a listing of its rooted forests by single-parent changes. -/
theorem rootedForestGrayCode (G : Graph n) (R : Fin n → Prop)
    (nonempty : ∃ r, R r) (conn : Graph.Connected G.adj) : G.Codes R := by
  obtain ⟨r,hr⟩ := nonempty
  obtain ⟨f,hf⟩ := Graph.connectedForest (G := G) r conn
  exact Graph.forestCodes (fun j _ => lineTheorem j) r hr
    ⟨_,hf.erase (fun x eq => eq.symm ▸ hr)⟩

/-- Theorem 1.1 for simple graphs. The root is fixed throughout. -/
theorem rootedTreeGrayCode (G : Graph n) (r : Fin n) (conn : Graph.Connected G.adj) :
    G.Codes (· = r) :=
  rootedForestGrayCode G (· = r) ⟨r,rfl⟩ conn

/-- The spanning trees of a finite connected graph have a Hamilton
path under single-edge exchanges sharing an endpoint. -/
theorem spanningTreeGrayCode (G : Graph n) (conn : Graph.Connected G.adj) :
    ∃ T U, Hamilton G.SpanningTree Graph.Exchange T U := by
  cases n with
  | zero =>
    let E : Fin 0 → Fin 0 → Prop := fun _ _ => False
    refine ⟨E,E,(Hamilton.singleton E Graph.Exchange).congr ?_⟩
    intro T
    exact iff_of_true (funext fun x => Fin.elim0 x)
      ⟨fun x => Fin.elim0 x,fun {x} => Fin.elim0 x,fun x => Fin.elim0 x,
        fun _ _ _ _ x => Fin.elim0 x⟩
  | succ _ => exact Graph.fromCodes (rootedTreeGrayCode G 0 conn)

/-- A parallel edge is identified by the unordered endpoint pair
together with its copy index. -/
theorem MultiGraph.orientation_iff (M : MultiGraph n) (r : Fin n)
    (T : Fin n → Fin n → Nat → Prop) :
    M.SpanningTree T ↔ ∃ f, M.Forest (· = r) f ∧ MultiGraph.Edges f = T ∧
      ∀ g, M.Forest (· = r) g → MultiGraph.Edges g = T → g = f := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := M.represents r h
    exact ⟨f,hf,rfl,fun _ hg eq => M.rigid hg hf eq⟩
  · rintro ⟨f,hf,rfl,_⟩
    exact M.representation hf

/-- §1.2 with parallel copies. Expand the simple support listing,
with one independent choice of edge copy at every nonroot. -/
theorem rootedMultiForestGrayCode (G : MultiGraph n) (R : Fin n → Prop)
    (nonempty : ∃ r, R r) (conn : Graph.Connected G.base.adj) : G.Codes R :=
  G.lift (rootedForestGrayCode G.base R nonempty conn)

/-- Theorem 1.1 with distinguishable parallel copies. -/
theorem rootedMultiTreeGrayCode (G : MultiGraph n) (r : Fin n)
    (conn : Graph.Connected G.base.adj) : G.Codes (· = r) :=
  G.lift (rootedTreeGrayCode G.base r conn)

/-- The undirected pivot result with distinguishable parallel copies. -/
theorem multiTreeGrayCode (G : MultiGraph n) (conn : Graph.Connected G.base.adj) :
    ∃ T U, Hamilton G.SpanningTree MultiGraph.Exchange T U := by
  cases n with
  | zero =>
    let E : Fin 0 → Fin 0 → Nat → Prop := fun _ _ _ => False
    refine ⟨E,E,(Hamilton.singleton E MultiGraph.Exchange).congr ?_⟩
    intro T
    exact iff_of_true (funext fun x => Fin.elim0 x)
      ⟨⟨fun x => Fin.elim0 x,fun {x} => Fin.elim0 x,fun x => Fin.elim0 x,
        fun _ _ _ _ x => Fin.elim0 x⟩,fun {x} => Fin.elim0 x,fun {x} => Fin.elim0 x,
        fun {x} => Fin.elim0 x⟩
  | succ _ => exact G.fromCodes (rootedMultiTreeGrayCode G 0 conn)

end Pivot
