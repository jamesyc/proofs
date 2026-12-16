module
public import Std

/-!
# Statements for the revised Erdős–Pósa bound

These definitions are shared by the Challenge and the proof. The only imports
are from the pinned Lean distribution.
-/

@[expose] public section
namespace ErdosPosa

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬adj v v

abbrev Region (V : Type) := V → Prop

def allVertices {V : Type} : Region V := fun _ => True

def minusList {V : Type} (R : Region V) (L : List V) : Region V :=
  fun v => R v ∧ v ∉ L

inductive Reach {V : Type} (G : Graph V) (R : Region V) (u : V) : V → Prop
  | refl (hu : R u) : Reach G R u u
  | step {v w} : Reach G R u v → G.adj v w → R w → Reach G R u w

def Connected {V : Type} (G : Graph V) : Prop :=
  ∀ u v, Reach G allVertices u v

structure Model {V P : Type} (H : Graph P) (G : Graph V) where
  branch : P → Region V
  inhabit : ∀ i, ∃ v, branch i v
  disjoint : ∀ {i j v}, branch i v → branch j v → i = j
  connected : ∀ i u v, branch i u → branch i v → Reach G (branch i) u v
  edges : ∀ {i j}, H.adj i j → ∃ u v, branch i u ∧ branch j v ∧ G.adj u v

def Model.support {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) : Region V := fun v => ∃ i, M.branch i v

def Model.In {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (R : Region V) : Prop := ∀ ⦃v⦄, M.support v → R v

def HasModel {V P : Type} (H : Graph P) (G : Graph V) (R : Region V) : Prop :=
  ∃ M : Model H G, M.In R

structure Packing {V P : Type} (H : Graph P) (G : Graph V)
    (R : Region V) (q : Nat) where
  model : Fin q → Model H G
  within : ∀ i, (model i).In R
  disjoint : ∀ {i j v}, (model i).support v → (model j).support v → i = j

def Cover {V P : Type} (H : Graph P) (G : Graph V) (R : Region V) (Z : List V) : Prop :=
  ¬HasModel H G (minusList R Z)

/-- A finite width decomposition. A tree is specified as a connected graph
in which deleting any edge destroys reachability between its endpoints. -/
structure TreeDecomposition {V : Type} (G : Graph V) (R : Region V) (w : Nat) where
  order : Nat
  tree : Graph (Fin (order+1))
  connected : Connected tree
  acyclic : ∀ {i j}, tree.adj i j →
    ¬Reach ({ adj := fun u v => tree.adj u v ∧ ¬((u=i ∧ v=j) ∨ (u=j ∧ v=i))
              symm := by
                rintro u v ⟨h,hn⟩
                refine ⟨tree.symm h, ?_⟩
                intro hv
                exact hn (hv.elim (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩)
                  (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩))
              loopless := fun _ h => tree.loopless _ h.1 } : Graph (Fin (order+1)))
      allVertices i j
  bag : Fin (order+1) → List V
  bound : ∀ i, (bag i).length ≤ w
  covers : ∀ ⦃v⦄, R v → ∃ i, v ∈ bag i
  edge_covered : ∀ ⦃u v⦄, R u → R v → G.adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  trace : ∀ v i j, v ∈ bag i → v ∈ bag j → Reach tree (fun d => v ∈ bag d) i j

def logBudget (k : Nat) : Nat := Nat.log2 (k+1) + 1

def Consecutive {s : Nat} (a b : Fin s) : Prop :=
  a.val+1 = b.val ∨ b.val+1 = a.val

def grid (s : Nat) : Graph (Fin s × Fin s) where
  adj a b := (a.1 = b.1 ∧ Consecutive a.2 b.2) ∨ (a.2 = b.2 ∧ Consecutive a.1 b.1)
  symm := fun h => h.elim (fun ⟨he,hd⟩ => Or.inl ⟨he.symm,hd.symm⟩)
    (fun ⟨he,hd⟩ => Or.inr ⟨he.symm,hd.symm⟩)
  loopless := by
    intro a h
    rcases h with ⟨_,hd⟩ | ⟨_,hd⟩ <;> unfold Consecutive at hd <;> omega

def gridSide (h : Nat) : Nat := 2*h+1

/-- Characterization of finite planar graphs by minor containment in a
square grid. The bounded-size grid assertion below is the RST input. -/
def GridPlanar {P : Type} (H : Graph P) : Prop :=
  ∃ s : Nat, Nonempty (Model H (grid s))

def GridUniversality : Prop :=
  ∀ h (H : Graph (Fin h)), 0 < h → GridPlanar H → Nonempty (Model H (grid (gridSide h)))

/-- Alon's subgraph-piercing theorem in the application of §1. It is an
explicit hypothesis here, not a new axiom in the Lean environment. -/
def AlonBound : Prop :=
  ∀ (h : Nat) (H : Graph (Fin h)) (V : Type) (G : Graph V) (R : Region V)
    (L : List V) (w k : Nat), (∀ v, R v → v ∈ L) →
      TreeDecomposition G R w → ¬Nonempty (Packing H G R (k+1)) →
      ∃ Z : List V, Z.length ≤ 2*w*h^2*k ∧ Cover H G R Z

def NinthGridSize (B p g : Nat) := B*(g+1)^9*(logBudget g)^p

/-- Chuzhoy–Tan's published ninth-power excluded-grid estimate, in the
integer form used by the revised paper. The shift by one in the side
length and the rounded-up logarithm accommodate absolute factors. -/
def NinthExcludedGridBound (B p : Nat) : Prop :=
  ∀ (s : Nat) (V : Type) (G : Graph V) (R : Region V) (L : List V),
    2 ≤ s → (∀ v, R v → v ∈ L) → ¬HasModel (grid s) G R →
      Nonempty (TreeDecomposition G R (NinthGridSize B p s))

/-- The revised paper's statement, with the explicit exponent 127. -/
def RevisedPaperStatement : Prop :=
  ∃ C : Nat, 0 < C ∧
    ∀ (h : Nat) (H : Graph (Fin h)), 0 < h → GridPlanar H →
      ∀ (V : Type) (G : Graph V) (R : Region V) (enum : List V),
      (∀ v, R v → v ∈ enum) → ∀ k : Nat, ¬Nonempty (Packing H G R (k+1)) →
      ∃ Z : List V, Z.length ≤ C*h^127*k*(k+1).log2 ∧ Cover H G R Z

end ErdosPosa
