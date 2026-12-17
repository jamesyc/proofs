module
public import BHPT.SmallCoreForest

@[expose] public section

/-! Measure the forest palette from a physical safe graph and two
independent lists of excluded labels. Neither an uncharged missing edge
nor a reuse of an earlier paid edge can count as a safe partner. -/
namespace BHPT.SmallCore

def maskForest (R banned : List (Fin w)) : List (Fin w) :=
  R.filter (fun a => !decide (a∈banned))

@[simp] theorem mem_maskForest {a : Fin w} {R banned : List (Fin w)} :
    a∈maskForest R banned ↔ a∈R ∧ a∉banned := by
  simp [maskForest]

theorem maskForest_nodup {R banned : List (Fin w)} (nd : R.Nodup) :
    (maskForest R banned).Nodup := nd.filter _

private theorem partition_filter_length (R : List (Fin w)) (test : Fin w→Bool) :
    R.length=(R.filter (fun a => !test a)).length+(R.filter test).length := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    cases hd : test a <;> simp [hd] <;> omega

theorem maskForest_length {R banned : List (Fin w)} (nd : R.Nodup) :
    R.length≤(maskForest R banned).length+banned.length := by
  let lost := R.filter (fun a => decide (a∈banned))
  have lostND : lost.Nodup := nd.filter _
  have subset : lost⊆banned := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  have split : R.length=(maskForest R banned).length+lost.length :=
    partition_filter_length R (fun a => decide (a∈banned))
  rw [split]
  exact Nat.add_le_add_left (lostND.length_le_of_subset subset) _

/-- Charge a globally banned label once and a lost physical neighbor
at its actual parent. Repetitions or overlap in the two charge lists
only make the bound weaker. -/
theorem safeForest_neighbors (safe available : Graph w)
    (R banned lost : List (Fin w)) (parent : Fin w) (nd : R.Nodup)
    (availableOff : ∀ a∈R, a∉lost → safe.Adj parent a → available.Adj parent a) :
    (forestNeighbors safe R parent).length ≤
      (forestNeighbors available (maskForest R banned) parent).length+
        banned.length+lost.length := by
  let old := forestNeighbors safe R parent
  let kept := maskForest old (banned++lost)
  have oldND : old.Nodup := forestNeighbors_nodup nd
  have keptND : kept.Nodup := maskForest_nodup oldND
  have included : kept⊆forestNeighbors available (maskForest R banned) parent := by
    intro a ha
    obtain ⟨oldA,no⟩ := mem_maskForest.mp ha
    obtain ⟨inR,oldEdge⟩ := mem_forestNeighbors.mp oldA
    have noBan : a∉banned := fun h => no (List.mem_append_left _ h)
    have noLoss : a∉lost := fun h => no (List.mem_append_right _ h)
    exact mem_forestNeighbors.mpr ⟨mem_maskForest.mpr ⟨inR,noBan⟩,availableOff a inR noLoss oldEdge⟩
  have h := maskForest_length (banned:=banned++lost) oldND
  change old.length ≤ kept.length+(banned++lost).length at h
  rw [List.length_append] at h
  have h' := keptND.length_le_of_subset included
  change old.length ≤ _
  omega

/-- This is the exact local deterministic forest step in Aggregate-core
§§4–5: input safe pairs, external unavailable neighbors, and live fixed
vertices, not an assumed low-forest embedding. -/
theorem completeForestFromReserve (T : Tree) (safe available : Graph w) (root : Fin T.order)
    (R banned : List (Fin w)) (lost : Fin w → List (Fin w))
    (usableParent : Fin w → Prop) (fixed done pending : List (Fin T.order))
    (initial : PartialEmbedding T.graph available (done++fixed)) (distinct : R.Nodup)
    (parentPool : ∀ a∈maskForest R banned, usableParent a)
    (layout : ((done++pending)++fixed).Nodup)
    (ordered : (done++pending).Pairwise (fun x y => T.graph.depth root x≤T.graph.depth root y))
    (length : (done++pending).length+banned.length≤R.length)
    (doneUsable : ∀ y∈done, usableParent (initial.image y))
    (partner : ∀ a, usableParent a → (done++pending).length+banned.length+(lost a).length≤
      (forestNeighbors safe R a).length)
    (availableOff : ∀ parent, usableParent parent →
      ∀ a∈R, a∉lost parent → safe.Adj parent a → available.Adj parent a)
    (notFixed : ∀ a∈maskForest R banned, ∀ y∈fixed, a≠initial.image y)
    (attached : ∀ x∈pending, ∀ y∈fixed, T.graph.Adj x y →
      ∀ a∈maskForest R banned, available.Adj a (initial.image y)) :
    ∃ f : PartialEmbedding T.graph available ((done++pending)++fixed),
      (∀ z∈done++fixed, f.image z=initial.image z) ∧
        ∀ z∈pending, f.image z∈R ∧ f.image z∉banned := by
  have lo := maskForest_length (banned:=banned) distinct
  have viable : (done++pending).length≤(maskForest R banned).length := by omega
  have adjacent (a : Fin w) (ha : usableParent a) :
      (done++pending).length≤(forestNeighbors available (maskForest R banned) a).length := by
    have reserves := safeForest_neighbors safe available R banned (lost a) a distinct (availableOff a ha)
    have paid := partner a ha
    omega
  obtain ⟨f,old,new⟩ := completeForest T available root (maskForest R banned) usableParent
    fixed done pending initial (maskForest_nodup distinct) parentPool layout ordered viable
    doneUsable adjacent notFixed attached
  exact ⟨f,old,fun z hz => mem_maskForest.mp (new z hz)⟩

end BHPT.SmallCore
