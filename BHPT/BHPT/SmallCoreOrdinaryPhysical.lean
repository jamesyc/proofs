module
public import BHPT.SmallCoreOrdinaryExposure
public import BHPT.SmallCoreForestRun

@[expose] public section

/-! Build the protected-row forest receipt on actual zones. In
particular the blacklisted host contacts are read from the same
available graph as the eventual row payment. -/
namespace BHPT.SmallCore
open SlotJoin

noncomputable def unavailableIn (H : Graph w) (pool : List (Fin w)) (y : Fin w) :
    List (Fin w) := by
  classical
  exact pool.filter fun x => decide (¬H.Adj y x)

theorem mem_unavailableIn {H : Graph w} {pool : List (Fin w)} {y x : Fin w} :
    x∈unavailableIn H pool y ↔ x∈pool ∧ ¬H.Adj y x := by
  classical
  simp [unavailableIn]

noncomputable def blockedRowAt (H : Graph w) (row : List (Edge w)) (a : Fin w) :
    List (Fin w) := by
  classical
  exact (vertices row).filter fun y => decide (¬H.Adj y a)

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

/-- Direct physical-stage invocation. The input is a genuine partial
map on the private anchor and preseeded high labels, a pool of safe
eligible hosts, and the actual row's available graph. No successful
forest or successful row assignment is assumed. -/
theorem run_physical_certified (H : Graph w) (row : List (Edge w)) (root : Fin G.order)
    (pool : List (Fin w)) (usable : Fin w→Prop) (fixed done pending : List (Fin G.order))
    (seed : PartialEmbedding G.graph H (done++fixed)) (floor j : Nat) (floorPos : 0<floor)
    (nd : pool.Nodup) (poolUsable : ∀ a∈pool, usable a)
    (layout : ((done++pending)++fixed).Nodup)
    (cover : ∀ x,x∈S.outside↔x∈((done++pending)++fixed))
    (ord : (done++pending).Pairwise (fun x y => G.graph.depth root x≤G.graph.depth root y))
    (room : floor+(done++pending).length≤pool.length)
    (preusable : ∀ y∈done,usable (seed.image y))
    (partner : ∀ a,usable a → floor+(done++pending).length≤(forestNeighbors H pool a).length)
    (notFixed : ∀ a∈pool,∀ y∈fixed,a≠seed.image y)
    (attached : ∀ x∈pending,∀ y∈fixed,G.graph.Adj x y → ∀ a∈pool,H.Adj a (seed.image y))
    (fixedFresh : ∀ x∈done++fixed,∀ y∈vertices row,H.Adj y (seed.image x))
    (poolApart : ∀ a∈pool,a∉vertices row)
    (localRoom : ∀ a∈pool,(blockedRowAt H row a).length≤j) :
    ∃ run : ForestRun w pending.length, run.enough floor ∧
      ∀ tr, run.Reached tr →
        ∃ A : S.ForestTrace H row pending (unavailableIn H pool) j tr,
          (∀ x∈done++fixed,A.place.image x=seed.image x) ∧
          ∀ x∈pending,A.place.image x∈pool := by
  classical
  obtain ⟨run,enough,real⟩ := runActualForest_inPalette G H root pool usable
    fixed done pending seed floor floorPos nd poolUsable layout ord room preusable partner notFixed attached
  refine ⟨run,enough,fun tr htr => ?_⟩
  obtain ⟨f,old,images,palette⟩ := real tr htr
  let place := f.relist cover
  have fOld (x : Fin G.order) (hx : x∈S.outside) (notNew : x∉pending) : x∈done++fixed := by
    have h := (cover x).mp hx
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact False.elim (notNew h)
    · exact List.mem_append_right _ h
  have oldFresh (x : Fin G.order) (hx : x∈S.outside) (notNew : x∉pending)
      (y : Fin w) (hy : y∈vertices row) : H.Adj y (place.image x) := by
    change H.Adj y (f.image x)
    rw [old x (fOld x hx notNew)]
    exact fixedFresh x (fOld x hx notNew) y hy
  refine ⟨⟨place,images,?_,?_,?_,?_⟩,old,palette⟩
  · intro x hx e he hit
    have hrow : place.image x∈vertices row := mem_vertices.mpr ⟨e,he,hit⟩
    by_cases h : x∈pending
    · exact poolApart _ (palette x h) hrow
    · exact H.adj_ne (oldFresh x hx h _ hrow) rfl
  · intro x hx y hy missing
    exact Classical.byContradiction (fun notNew => missing (oldFresh x hx notNew y hy))
  · intro y _ x hx
    rw [mem_unavailableIn]
    exact ⟨fun miss => ⟨palette x hx,miss⟩, And.right⟩
  · intro x hx
    exact localRoom (f.image x) (palette x hx)


theorem run_from_physical_zones (H : Graph w) (row : List (Edge w)) (root : Fin G.order)
    (pool : List (Fin w)) (usable : Fin w→Prop) (fixed done pending : List (Fin G.order))
    (seed : PartialEmbedding G.graph H (done++fixed)) (floor j : Nat) (floorPos : 0<floor)
    (nd : pool.Nodup) (poolUsable : ∀ a∈pool, usable a)
    (layout : ((done++pending)++fixed).Nodup)
    (cover : ∀ x,x∈S.outside↔x∈((done++pending)++fixed))
    (ord : (done++pending).Pairwise (fun x y => G.graph.depth root x≤G.graph.depth root y))
    (room : floor+(done++pending).length≤pool.length)
    (preusable : ∀ y∈done,usable (seed.image y))
    (partner : ∀ a,usable a → floor+(done++pending).length≤(forestNeighbors H pool a).length)
    (notFixed : ∀ a∈pool,∀ y∈fixed,a≠seed.image y)
    (attached : ∀ x∈pending,∀ y∈fixed,G.graph.Adj x y → ∀ a∈pool,H.Adj a (seed.image y))
    (fixedFresh : ∀ x∈done++fixed,∀ y∈vertices row,H.Adj y (seed.image x))
    (poolApart : ∀ a∈pool,a∉vertices row)
    (localRoom : ∀ a∈pool,(blockedRowAt H row a).length≤j) :
    ∃ run : ForestRun w pending.length, run.enough floor ∧
      ∀ tr, run.Reached tr → Nonempty (S.ForestTrace H row pending (unavailableIn H pool) j tr) := by
  obtain ⟨run,ok,all⟩ := S.run_physical_certified H row root pool usable fixed done pending
    seed floor j floorPos nd poolUsable layout cover ord room preusable partner notFixed attached
    fixedFresh poolApart localRoom
  refine ⟨run,ok,fun tr hr => ?_⟩
  obtain ⟨A,_,_⟩ := all tr hr
  exact ⟨A⟩

end OrdinarySlots
end BHPT.SmallCore
