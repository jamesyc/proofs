module
public import BHPT.GraphPruning
public import BHPT.Traversal

@[expose] public section

/-! The host-independent skeleton, pins and free jobs all live on
original guest vertices. No assigned host or matching is part of this
interface. -/
namespace BHPT.AtomPrep

structure OriginalAtom (T : Tree) (K : Nat) where
  free : List (Fin T.order)
  fixed : List (Fin T.order)
  freeDistinct : free.Nodup
  fixedDistinct : fixed.Nodup
  fresh : ∀ x∈free,x∉fixed
  positive : 0 < free.length
  small : free.length ≤ K
  boundary : fixed.length ≤ 2
  connected : ∀ x∈free,∀ y∈free,Nonempty ((T.graph.induce free).Path x y)
  contact : ∀ p∈fixed,∃ x∈free,T.graph.Adj p x
  single : ∀ p∈fixed,∀ x∈free,∀ y∈free,T.graph.Adj p x→T.graph.Adj p y→x=y

structure AnchorTopology (T : Tree) (K : Nat) where
  hubs : List (Fin T.order)
  skeleton : List (Fin T.order)
  pins : Fin T.order → List (Fin T.order)
  newOrder : List (Fin T.order)
  direct : Fin T.order → List (Fin T.order)
  bridge : Fin T.order → List (Fin T.order)
  atoms : List (OriginalAtom T K)
  terminal : List (Fin T.order)
  parent : Fin T.order → Fin T.order

namespace AnchorTopology

variable {T : Tree} {K : Nat} (D : AnchorTopology T K)

def old := D.skeleton ++ D.hubs.flatMap D.pins
def anchors := D.old ++ D.newOrder
def earlier (a : Fin T.order) := D.direct a ++ D.bridge a

def Prior (x y : Fin T.order) : Prop :=
  x∈D.old ∨ (x∈D.newOrder ∧ D.newOrder.idxOf x < D.newOrder.idxOf y)

def Spanned (x y : Fin T.order) : Prop :=
  x≠y ∧ ∃ B∈D.atoms,x∈B.fixed ∧ y∈B.fixed

/-- Exact source-side contract before any random trials. The two-link
case has a designated old, direct, nonhub skeleton endpoint. -/
structure Sound : Prop where
  hubsDistinct : D.hubs.Nodup
  hubsInside : D.hubs ⊆ D.skeleton
  anchorsDistinct : D.anchors.Nodup
  pinsExact : ∀ h p,p∈D.pins h ↔ h∈D.hubs ∧ p∉D.skeleton ∧ T.graph.Adj h p
  pinsPendant : ∀ h p,p∈D.pins h→∀ y∈D.old,T.graph.Adj p y→y=h
  terminalsDistinct : D.terminal.Nodup
  terminalFree : ∀ x∈D.terminal,x∉D.anchors
  parentActive : ∀ x∈D.terminal,D.parent x∉D.terminal
  parentEdge : ∀ x∈D.terminal,T.graph.Adj x (D.parent x)
  parentOnly : ∀ x∈D.terminal,∀ y,T.graph.Adj x y→y=D.parent x
  parentUnique : ∀ x∈D.terminal,∀ y∈D.terminal,D.parent x=D.parent y→x=y
  atomsDistinct : D.atoms.Nodup
  freeCover : ∀ x,(∃ B∈D.atoms,x∈B.free) ↔ x∉D.anchors ∧ x∉D.terminal
  freeUnique : ∀ A∈D.atoms,∀ B∈D.atoms,∀ x∈A.free,x∈B.free→A=B
  boundaryRole : ∀ A∈D.atoms,∀ p∈A.fixed,p∈D.anchors
  freeEdges : ∀ A∈D.atoms,∀ x∈A.free,∀ y,T.graph.Adj x y→y∉D.terminal→y∈A.free ∨ y∈A.fixed
  noOldSpan : ∀ x∈D.old,∀ y∈D.old,¬D.Spanned x y
  directExact : ∀ a p,p∈D.direct a ↔ a∈D.newOrder ∧ D.Prior p a ∧ T.graph.Adj p a
  bridgeExact : ∀ a p,p∈D.bridge a ↔ a∈D.newOrder ∧ D.Prior p a ∧ D.Spanned p a
  earlierDistinct : ∀ a,(D.earlier a).Nodup
  earlierSmall : ∀ a,(D.earlier a).length≤2
  meeting : ∀ a,2≤(D.earlier a).length→∃ p∈D.direct a,p∈D.skeleton ∧ p∉D.hubs

theorem Sound.newOrder_nodup (h : D.Sound) : D.newOrder.Nodup :=
  (List.nodup_append.mp h.anchorsDistinct).2.1

theorem Sound.old_nodup (h : D.Sound) : D.old.Nodup :=
  (List.nodup_append.mp h.anchorsDistinct).1

theorem Sound.skeleton_nodup (h : D.Sound) : D.skeleton.Nodup :=
  (List.nodup_append.mp (h.old_nodup D)).1

theorem Sound.earlier_prior (h : D.Sound) {a p} (m : p∈D.earlier a) : D.Prior p a := by
  rcases List.mem_append.mp m with d|b
  · exact ((h.directExact a p).mp d).2.1
  · exact ((h.bridgeExact a p).mp b).2.1

end AnchorTopology

abbrev AtomDecomposition {g : Nat} (F : Family g) (K : Nat) :=
  (i : Fin g) → AnchorTopology (F i) K

namespace AtomDecomposition

variable {g K : Nat} {F : Family g} (D : AtomDecomposition F K)

def jobs : List ((i : Fin g) × OriginalAtom (F i) K) :=
  (List.finRange g).flatMap (fun i => (D i).atoms.map (Sigma.mk i))

def Sound : Prop := ∀ i,(D i).Sound

end AtomDecomposition
end BHPT.AtomPrep
