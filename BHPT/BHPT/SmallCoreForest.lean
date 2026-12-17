module
public import BHPT.SmallCorePartial

@[expose] public section

/-! Greedy completion of an actual forest after fixing some labels.
The remaining graph need not be a standalone Tree: source depth is
read in the original tree before deleting any label. -/
namespace BHPT.SmallCore

/-- Select an unoccupied host for this vertex, taking account of both
the unique earlier low neighbor and *all* fixed high attachments. -/
theorem forest_at_least_one (T : Tree) (H : Graph w) (root : Fin T.order)
    {done fixed : List (Fin T.order)} (f : PartialEmbedding T.graph H (done++fixed))
    (x : Fin T.order) (R : List (Fin w)) (usableParent : Fin w → Prop)
    (distinct : R.Nodup) (length : done.length<R.length)
    (earlier : ∀ y∈done, T.graph.depth root y≤T.graph.depth root x)
    (doneUsable : ∀ y∈done, usableParent (f.image y))
    (partner : ∀ a, usableParent a → done.length<(forestNeighbors H R a).length)
    (notFixed : ∀ a∈R, ∀ y∈fixed, a≠f.image y)
    (attached : ∀ y∈fixed, T.graph.Adj x y → ∀ a∈R, H.Adj a (f.image y)) :
    ∃ a∈R, a∉(done++fixed).map f.image ∧
      ∀ y∈done++fixed, T.graph.Adj x y → H.Adj a (f.image y) := by
  classical
  have valid (a : Fin w) (ha : a∈R) (fresh : a∉done.map f.image)
      (low : ∀ y∈done, T.graph.Adj x y → H.Adj a (f.image y)) :
      a∉(done++fixed).map f.image ∧
        ∀ y∈done++fixed, T.graph.Adj x y → H.Adj a (f.image y) := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hy with hy | hy
      · exact fresh (List.mem_map.mpr ⟨y,hy,e⟩)
      · exact notFixed a ha y hy e.symm
    · intro y hy edge
      rcases List.mem_append.mp hy with hy | hy
      · exact low y hy edge
      · exact attached y hy edge a ha
  by_cases h : ∃ y∈done, T.graph.Adj x y
  · obtain ⟨y,hy,xy⟩ := h
    obtain ⟨a,ha,fresh⟩ := fresh_of_length_lt
      (banned := done.map f.image) (forestNeighbors_nodup distinct)
      (by simpa only [List.length_map] using partner _ (doneUsable y hy))
    obtain ⟨inR,e⟩ := mem_forestNeighbors.mp ha
    refine ⟨a,inR,valid a inR fresh ?_⟩
    intro z hz xz
    have equal := earlier_neighbor_unique T root xz xy (earlier z hz) (earlier y hy)
    rw [equal]
    exact H.adj_symm e
  · obtain ⟨a,ha,fresh⟩ := fresh_of_length_lt (banned := done.map f.image) distinct
      (by simpa only [List.length_map] using length)
    exact ⟨a,ha,valid a ha fresh (fun y hy e => False.elim (h ⟨y,hy,e⟩))⟩

/-- Complete every pending low vertex of one guest using actual
available edges. Fixed donor labels are not charged against the
within-palette injectivity budget. A seeded low anchor only needs
the same partner-list bounds as the other possible low parents. -/
theorem completeForest (T : Tree) (H : Graph w) (root : Fin T.order)
    (R : List (Fin w)) (usableParent : Fin w → Prop) (fixed done pending : List (Fin T.order))
    (initial : PartialEmbedding T.graph H (done++fixed))
    (distinct : R.Nodup) (parentPool : ∀ a∈R, usableParent a)
    (layout : ((done++pending)++fixed).Nodup)
    (ordered : (done++pending).Pairwise (fun x y => T.graph.depth root x≤T.graph.depth root y))
    (length : (done++pending).length≤R.length)
    (doneUsable : ∀ y∈done, usableParent (initial.image y))
    (partner : ∀ a, usableParent a → (done++pending).length≤(forestNeighbors H R a).length)
    (notFixed : ∀ a∈R, ∀ y∈fixed, a≠initial.image y)
    (attached : ∀ x∈pending, ∀ y∈fixed, T.graph.Adj x y → ∀ a∈R, H.Adj a (initial.image y)) :
    ∃ f : PartialEmbedding T.graph H ((done++pending)++fixed),
      (∀ z∈done++fixed, f.image z=initial.image z) ∧ ∀ z∈pending, f.image z∈R := by
  induction pending generalizing done with
  | nil =>
      let f := initial.relist (nextLive := (done++[])++fixed) (by simp)
      exact ⟨f,fun _ _ => rfl, by simp⟩
  | cons x xs ih =>
      have earlier (y : Fin T.order) (hy : y∈done) :
          T.graph.depth root y≤T.graph.depth root x :=
        (List.pairwise_append.mp ordered).2.2 _ hy _ (List.mem_cons_self)
      have hx : x∉done++fixed := by
        have left := List.nodup_append.mp layout
        intro hx
        rcases List.mem_append.mp hx with hd | hf
        · exact (List.nodup_append.mp left.1).2.2 x hd x List.mem_cons_self rfl
        · exact left.2.2 x (List.mem_append_right done List.mem_cons_self) x hf rfl
      have extra : done.length<(done++x::xs).length := by simp
      obtain ⟨a,inR,free,edge⟩ := forest_at_least_one T H root initial x R usableParent
        distinct (Nat.lt_of_lt_of_le extra length) earlier doneUsable
        (fun a h => Nat.lt_of_lt_of_le extra (partner a h)) notFixed (attached x List.mem_cons_self)
      let plus := initial.grow x a hx free edge
      let next := plus.relist (nextLive := (done++[x])++fixed) (by
        intro y
        simp [List.mem_append,or_assoc,or_comm])
      have same (y : Fin T.order) (hy : y∈done++fixed) : next.image y=initial.image y :=
        initial.grow_old hx free edge hy
      have atX : next.image x=a := initial.grow_self hx free edge
      have split : (done++[x])++xs = done++x::xs := by simp [List.append_assoc]
      have usable (y : Fin T.order) (hy : y∈done++[x]) : usableParent (next.image y) := by
        rcases List.mem_append.mp hy with hy | hy
        · rw [same _ (List.mem_append_left _ hy)]
          exact doneUsable y hy
        · have : y=x := List.mem_singleton.mp hy
          rw [this,atX]
          exact parentPool a inR
      obtain ⟨out,ext,pool⟩ := ih (done++[x]) next (by rwa [split])
        (by rwa [split]) (by rwa [split]) usable (by rwa [split])
        (by
          intro b hb y hy
          rw [same _ (List.mem_append_right _ hy)]
          exact notFixed b hb y hy)
        (by
          intro z hz y hy e b hb
          rw [same _ (List.mem_append_right _ hy)]
          exact attached z (List.mem_cons_of_mem _ hz) y hy e b hb)
      let result := out.relist (nextLive := (done++x::xs)++fixed) (by rw [split]; simp)
      refine ⟨result,?_,?_⟩
      · intro y hy
        have extended : y∈(done++[x])++fixed := by
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ (List.mem_append_left _ hy)
          · exact List.mem_append_right _ hy
        exact (ext y extended).trans (same y hy)
      · intro y hy
        rcases List.mem_cons.mp hy with eq | hy'
        · have hx' : x∈(done++[x])++fixed :=
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
          subst y
          change out.image x∈R
          rw [ext x hx',atX]
          exact inR
        · exact pool y hy'

end BHPT.SmallCore
