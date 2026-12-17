module
public import BHPT.SmallCoreAnchor

@[expose] public section

/-! Exact partial embeddings into an available (not necessarily complete)
host graph. Availability is expressed on actual host edges. -/
namespace BHPT.SmallCore

/-- Internal orientation is irrelevant: all currently realized source
edges are paid in the supplied available simple graph. -/
structure PartialEmbedding (G : Graph v) (H : Graph w) (live : List (Fin v)) where
  image : Fin v → Fin w
  injectiveOn : ∀ {x y}, x ∈ live → y ∈ live → image x = image y → x = y
  adjacent : ∀ {x y}, x ∈ live → y ∈ live → G.Adj x y → H.Adj (image x) (image y)

namespace PartialEmbedding

variable {v w : Nat} {G : Graph v} {H : Graph w}
variable {live nextLive : List (Fin v)}

/-- Change the listing of live labels, not the partial map. -/
def relist (f : PartialEmbedding G H live) (same : ∀ x, x∈nextLive ↔ x∈live) :
    PartialEmbedding G H nextLive where
  image := f.image
  injectiveOn := fun hx hy e => f.injectiveOn ((same _).1 hx) ((same _).1 hy) e
  adjacent := fun hx hy e => f.adjacent ((same _).1 hx) ((same _).1 hy) e

/-- Add one true vertex, protecting every already realized edge. -/
def grow (f : PartialEmbedding G H live) (x : Fin v) (a : Fin w)
    (new : x∉live) (free : a∉live.map f.image)
    (edges : ∀ y∈live, G.Adj x y → H.Adj a (f.image y)) :
    PartialEmbedding G H (x::live) := by
  let g (z : Fin v) := if z=x then a else f.image z
  have old {z : Fin v} (hz : z∈live) : g z=f.image z := by
    have h : z≠x := fun e => new (e ▸ hz)
    simp [g,h]
  refine ⟨g,?_,?_⟩
  · intro y z hy hz e
    rcases List.mem_cons.mp hy with ye | hy'
    · subst y
      rcases List.mem_cons.mp hz with ze | hz'
      · exact ze.symm
      · exfalso
        apply free
        rw [old hz'] at e
        exact List.mem_map.mpr ⟨z,hz',by simpa [g] using e.symm⟩
    · rcases List.mem_cons.mp hz with ze | hz'
      · subst z
        exfalso
        apply free
        rw [old hy'] at e
        exact List.mem_map.mpr ⟨y,hy',by simpa [g] using e⟩
      · exact f.injectiveOn hy' hz' ((old hy').symm.trans (e.trans (old hz')))
  · intro y z hy hz e
    rcases List.mem_cons.mp hy with ye | hy'
    · subst y
      rcases List.mem_cons.mp hz with ze | hz'
      · exact False.elim (G.adj_ne e ze.symm)
      · rw [show g x=a by simp [g],old hz']
        exact edges z hz' e
    · rcases List.mem_cons.mp hz with ze | hz'
      · subst z
        rw [old hy',show g x=a by simp [g]]
        exact H.adj_symm (edges y hy' (G.adj_symm e))
      · rw [old hy',old hz']
        exact f.adjacent hy' hz' e

@[simp] theorem grow_self (f : PartialEmbedding G H live) (new : x∉live)
    (free : a∉live.map f.image) (edges : ∀ y∈live, G.Adj x y → H.Adj a (f.image y)) :
    (f.grow x a new free edges).image x=a := by
  simp [grow]

theorem grow_old (f : PartialEmbedding G H live) (new : x∉live)
    (free : a∉live.map f.image) (edges : ∀ y∈live, G.Adj x y → H.Adj a (f.image y))
    {y : Fin v} (hy : y∈live) :
    (f.grow x a new free edges).image y=f.image y := by
  have ne : y≠x := fun e => new (e ▸ hy)
  simp [grow,ne]

def ofFull (f : Edge.Embedding v w)
    (edges : ∀ {x y}, G.Adj x y → H.Adj (f.toFun x) (f.toFun y))
    (live : List (Fin v)) : PartialEmbedding G H live where
  image := f.toFun
  injectiveOn := fun _ _ e => f.injective e
  adjacent := fun _ _ e => edges e

/-- A completed live set provides the actual injective vertex map. -/
def toFull (f : PartialEmbedding G H live) (full : ∀ x, x∈live) :
    Edge.Embedding v w where
  toFun := f.image
  injective := fun e => f.injectiveOn (full _) (full _) e

end PartialEmbedding

/-- A list of distinct offered labels beats any shorter list of
forbidden labels (which may itself have repetitions). -/
theorem fresh_of_length_lt {offered banned : List (Fin w)}
    (nd : offered.Nodup) (length : banned.length < offered.length) :
    ∃ u∈offered, u∉banned := by
  classical
  apply Classical.byContradiction
  intro h
  have subset : offered⊆banned := by
    intro u hu
    exact Classical.byContradiction (fun hu' => h ⟨u,hu,hu'⟩)
  have := nd.length_le_of_subset subset
  omega

noncomputable def forestNeighbors (H : Graph w) (R : List (Fin w)) (a : Fin w) :
    List (Fin w) := by
  classical
  exact R.filter (fun b => decide (H.Adj a b))

@[simp] theorem mem_forestNeighbors {H : Graph w} {R : List (Fin w)} {a b : Fin w} :
    b∈forestNeighbors H R a ↔ b∈R ∧ H.Adj a b := by
  classical
  simp [forestNeighbors]

theorem forestNeighbors_nodup {H : Graph w} {R : List (Fin w)} {a : Fin w}
    (nd : R.Nodup) : (forestNeighbors H R a).Nodup := by
  classical
  exact nd.filter _

end BHPT.SmallCore
