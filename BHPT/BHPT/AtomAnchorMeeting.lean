module
public import BHPT.AtomAnchorStep

@[expose] public section

namespace BHPT.AtomPrep

open PinMerge
variable {T : Tree} {K v g k : Nat}

def AnchorTopology.nonhubIDs (D : AnchorTopology T K) : List (Fin T.order) :=
  D.skeleton.filter (fun p => decide (p∉D.hubs))

theorem AnchorTopology.nonhub_inside_placed (D : AnchorTopology T K) (p : Fin T.order)
    (m : p∈D.nonhubIDs) (k : Nat) : p∈D.placedIDs k :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp m).1)

def AnchorPrefix.NewAway {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (Q : Name v g→Name v g→Prop) (r : Nat) : Prop :=
  ∀ x∈D.nonhubIDs,∀ y∈D.newOrder.take k,¬Within Q r (.inl (A.label x)) (.inl (A.label y))

theorem AnchorPrefix.new_away_initial {D : AnchorTopology T K} (A : AnchorPrefix D 0 v)
    (Q : Name v g→Name v g→Prop) (r : Nat) : A.NewAway Q r := by
  intro x _ y hy
  simp at hy

theorem OriginalAnchorReceipt.new_away_preserved {D : AnchorTopology T K} {A : AnchorPrefix D k v}
    {S : AnchorGuardStock v g} {i : Fin g} {tags : AnchorTags v g}
    {hk : k<D.newOrder.length} {oldSlots : List (Fin v)} {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt A S i tags hk oldSlots oldEdges charge) (good : D.Sound)
    (prior : A.NewAway (hubIncidence (rosterHome S.fixedHubs)) S.radius) :
    (R.nextPrefix good).NewAway (hubIncidence (rosterHome S.fixedHubs)) S.radius := by
  intro x hx y hy
  have keepX := R.previous_labels_preserved good (D.nonhub_inside_placed x hx k)
  rw [keepX]
  rw [List.take_succ_eq_append_getElem hk,List.mem_append,List.mem_singleton] at hy
  rcases hy with m|rfl
  · have keepY := R.previous_labels_preserved good (List.mem_append_right D.old m)
    rw [keepY]
    exact prior x hx y m
  · have m : A.label x∈A.predecessorGuard hk := List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have p := (AnchorGuardStock.rules R.allowed).2.2.1 (A.label x) m
    simpa [OriginalAnchorReceipt.nextPrefix,AnchorPrefix.extend,AnchorTopology.current] using p

private theorem two_distinct_in {α : Type} {L : List α} {x y : α}
    (a : x∈L) (b : y∈L) (e : x≠y) : 2≤L.length := by
  have nd : [x,y].Nodup := by simp [e]
  have sub : [x,y] ⊆ L := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hz.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)
  exact List.Nodup.length_le_of_subset nd sub

private theorem third_point_in_two {α : Type} {L : List α} {x y z : α}
    (a : x∈L) (b : y∈L) (c : z∈L) (e : x≠y) (small : L.length≤2) :
    z=x ∨ z=y := by
  classical
  by_cases q : z=x ∨ z=y
  · exact q
  · have xz : z≠x := fun h => q (.inl h)
    have yz : z≠y := fun h => q (.inr h)
    have nd : [z,x,y].Nodup := by simp [xz,yz,e]
    have sub : [z,x,y] ⊆ L := by
      intro u m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact c
      · exact a
      · exact b
    have n := List.Nodup.length_le_of_subset nd sub
    change 3≤L.length at n
    omega

/-- The two-old meeting ambiguity is settled on original IDs.
At least one predecessor is old nonhub, and any other old
predecessor is nonhub too. If the second predecessor is new,
its earlier accepted transition avoided the full nonhub skeleton. -/
theorem AnchorPrefix.earlier_label_geometry {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (good : D.Sound) (meeting : D.MeetingOlder) (hk : k<D.newOrder.length)
    (H : List (HubPlacement v g)) (r : Nat)
    (oldFar : ∀ x∈D.nonhubIDs,∀ y∈D.nonhubIDs,x≠y→
      ¬Within (hubIncidence (rosterHome H)) r (.inl (A.label x)) (.inl (A.label y)))
    (newFar : A.NewAway (hubIncidence (rosterHome H)) r) :
    ∀ u∈A.earlierLabels hk,∀ w∈A.earlierLabels hk,u≠w→
      ¬Within (hubIncidence (rosterHome H)) r (.inl u) (.inl w) := by
  intro u um w wm uw
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp um
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp wm
  have pq : p≠q := fun e => uw (congrArg A.label e)
  let a := D.current k hk
  have two := two_distinct_in pm qm pq
  obtain ⟨r₀,dr,sr,hr⟩ := good.meeting a two
  have near : r₀∈D.earlier a := List.mem_append_left _ dr
  have z : r₀=p ∨ r₀=q := third_point_in_two pm qm near pq (good.earlierSmall a)
  have oldOne (p q : Fin T.order) (pOld : p∈D.nonhubIDs) (qM : q∈D.earlier a) (neq : p≠q) :
      ¬Within (hubIncidence (rosterHome H)) r (.inl (A.label p)) (.inl (A.label q)) := by
    rcases good.earlier_prior D qM with old|⟨qNew,qIdx⟩
    · obtain ⟨qS,qH⟩ := meeting a two q qM old
      exact oldFar p pOld q (List.mem_filter.mpr ⟨qS,decide_eq_true qH⟩) neq
    · have idx := D.current_index good k hk
      change D.newOrder.idxOf q<D.newOrder.idxOf (D.current k hk) at qIdx
      rw [idx] at qIdx
      exact newFar p pOld q ((D.mem_taken_iff good k q).mpr ⟨qNew,qIdx⟩)
  have oldM : r₀∈D.nonhubIDs := List.mem_filter.mpr ⟨sr,decide_eq_true hr⟩
  rcases z with eq|eq
  · exact oldOne p q (eq ▸ oldM) qm pq
  · intro reverse
    exact oldOne q p (eq ▸ oldM) pm pq.symm (radius_reverse (hub_incidence_symm (rosterHome H)) reverse)

end BHPT.AtomPrep
