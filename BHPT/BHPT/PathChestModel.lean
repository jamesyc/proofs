module
public import BHPT.Model

@[expose] public section

/-! Stage G: the exact finite chest and its rim.  The two sides
have *different* free-site stocks even at the same physical index.
No regularity, orientation, or decomposition is built into a chest. -/

namespace BHPT.PathCase

/-- The active paired indices have size b.  The unfinished guests
are a separate finite type of size j.  An arc (x,y) consumes
(-x,+y); a request (s,z) has its two ends at -z and +z. -/
structure Chest (b j : Nat) where
  cross : List (Fin b × Fin b)
  cross_nodup : cross.Nodup
  cross_ne : ∀ a ∈ cross, a.1 ≠ a.2
  minus : Graph b
  plus : Graph b
  freeMinus : Fin j → Fin b → Bool
  freePlus : Fin j → Fin b → Bool
  pending : List (Fin j × Fin b)
  pending_nodup : pending.Nodup
  total : cross.length = pending.length
  minus_degree : ∀ z, minus.degree z =
    cross.countP (fun a => a.1 == z) + pending.countP (fun a => a.2 == z)
  plus_degree : ∀ z, plus.degree z =
    cross.countP (fun a => a.2 == z) + pending.countP (fun a => a.2 == z)

/-- The index-distinct walk -z, -x, +y, +z in row s.
Vertex and edge stocks are verified separately, below. -/
structure Diamond (b j : Nat) where
  x : Fin b
  y : Fin b
  z : Fin b
  s : Fin j
  x_ne_y : x ≠ y
  z_ne_x : z ≠ x
  z_ne_y : z ≠ y
  deriving DecidableEq

namespace Diamond

variable {b j : Nat} (d : Diamond b j)

def arc : Fin b × Fin b := (d.x, d.y)
def minusEdge : Edge b := Edge.ofDistinct d.z d.x d.z_ne_x
def plusEdge : Edge b := Edge.ofDistinct d.z d.y d.z_ne_y
def req : Fin j × Fin b := (d.s, d.z)
def minusSlot : Fin j × Fin b := (d.s, d.x)
def plusSlot : Fin j × Fin b := (d.s, d.y)

end Diamond

/-- Exact cover of the four obligatory stocks, partial packing
of each of the two actual guest-site stocks. -/
structure Chest.Uses {b j : Nat} (C : Chest b j) (D : List (Diamond b j)) : Prop where
  cross : (D.map Diamond.arc).Perm C.cross
  minus : (D.map Diamond.minusEdge).Perm C.minus.edges
  plus : (D.map Diamond.plusEdge).Perm C.plus.edges
  pending : (D.map Diamond.req).Perm C.pending
  minusFresh : ∀ d ∈ D, C.freeMinus d.s d.x = true
  plusFresh : ∀ d ∈ D, C.freePlus d.s d.y = true
  minusOnce : (D.map Diamond.minusSlot).Nodup
  plusOnce : (D.map Diamond.plusSlot).Nodup

def Chest.Solved {b j : Nat} (C : Chest b j) : Prop :=
  ∃ D : List (Diamond b j), C.Uses D

end BHPT.PathCase
