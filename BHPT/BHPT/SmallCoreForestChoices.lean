module
public import BHPT.SmallCoreForestOrder

@[expose] public section

/-! The complete list of admissible low-forest next choices. Merely
picking one witness is not enough to justify a uniform exposure. -/
namespace BHPT.SmallCore

noncomputable def forestChoices {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (f : PartialEmbedding G H live) (x : Fin v) (R : List (Fin w)) : List (Fin w) := by
  classical
  exact R.filter (fun a => decide (a∉live.map f.image ∧
    ∀ y∈live, G.Adj x y → H.Adj a (f.image y)))

@[simp] theorem mem_forestChoices {G : Graph v} {H : Graph w} {live : List (Fin v)}
    {f : PartialEmbedding G H live} {x : Fin v} {R : List (Fin w)} {a : Fin w} :
    a∈forestChoices f x R ↔ a∈R ∧ a∉live.map f.image ∧
      ∀ y∈live, G.Adj x y → H.Adj a (f.image y) := by
  classical
  simp [forestChoices]

theorem forestChoices_nodup {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (f : PartialEmbedding G H live) (x : Fin v) {R : List (Fin w)} (nd : R.Nodup) :
    (forestChoices f x R).Nodup := by
  classical
  exact nd.filter _

/-- Every admissible prefix retains the entire requested probability
denominator, not just one feasible next label. -/
theorem forestChoices_lower (T : Tree) (H : Graph w) (root : Fin T.order)
    {done fixed : List (Fin T.order)} (f : PartialEmbedding T.graph H (done++fixed))
    (x : Fin T.order) (R : List (Fin w)) (usableParent : Fin w → Prop) (target : Nat)
    (distinct : R.Nodup) (length : target+done.length≤R.length)
    (earlier : ∀ y∈done, T.graph.depth root y≤T.graph.depth root x)
    (doneUsable : ∀ y∈done, usableParent (f.image y))
    (partner : ∀ a, usableParent a → target+done.length≤(forestNeighbors H R a).length)
    (notFixed : ∀ a∈R, ∀ y∈fixed, a≠f.image y)
    (attached : ∀ y∈fixed, T.graph.Adj x y → ∀ a∈R, H.Adj a (f.image y)) :
    target≤(forestChoices f x R).length := by
  classical
  have compare (L : List (Fin w)) (nd : L.Nodup) (size : target+done.length≤L.length)
      (ok : ∀ a∈L, a∈R ∧ ∀ y∈done, T.graph.Adj x y → H.Adj a (f.image y)) :
      target≤(forestChoices f x R).length := by
    let safe := maskForest L (done.map f.image)
    have sub : safe⊆forestChoices f x R := by
      intro a ha
      obtain ⟨inL,fresh⟩ := mem_maskForest.mp ha
      obtain ⟨inR,low⟩ := ok a inL
      refine mem_forestChoices.mpr ⟨inR,?_,?_⟩
      · intro full
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp full
        rcases List.mem_append.mp hy with hy | hy
        · exact fresh (List.mem_map.mpr ⟨y,hy,eq⟩)
        · exact notFixed a inR y hy eq.symm
      · intro y hy adj
        rcases List.mem_append.mp hy with hy | hy
        · exact low y hy adj
        · exact attached y hy adj a inR
    have enough := maskForest_length (banned:=done.map f.image) nd
    have safeND : safe.Nodup := maskForest_nodup nd
    have useful : safe.length≤(forestChoices f x R).length := safeND.length_le_of_subset sub
    change L.length≤safe.length+(done.map f.image).length at enough
    rw [List.length_map] at enough
    omega
  by_cases h : ∃ y∈done, T.graph.Adj x y
  · obtain ⟨y,hy,xy⟩ := h
    apply compare (forestNeighbors H R (f.image y)) (forestNeighbors_nodup distinct)
      (partner _ (doneUsable y hy))
    intro a ha
    obtain ⟨inR,edge⟩ := mem_forestNeighbors.mp ha
    refine ⟨inR,?_⟩
    intro z hz xz
    rw [earlier_neighbor_unique T root xz xy (earlier z hz) (earlier y hy)]
    exact H.adj_symm edge
  · exact compare R distinct length (fun a ha =>
      ⟨ha,fun y hy xy => False.elim (h ⟨y,hy,xy⟩)⟩)

/-- Even if a counted set is given with repetitions, a contact sum at
one draw sees no more distinct targets than the supplied length. -/
theorem forestChoices_hits {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (f : PartialEmbedding G H live) (x : Fin v) {R : List (Fin w)} (nd : R.Nodup)
    (targets : List (Fin w)) :
    ((forestChoices f x R).filter (fun a => decide (a∈targets))).length≤targets.length := by
  let good := (forestChoices f x R).filter (fun a => decide (a∈targets))
  have unique : good.Nodup := (forestChoices_nodup f x nd).filter _
  exact unique.length_le_of_subset (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

end BHPT.SmallCore
