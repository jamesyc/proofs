module
public import BHPT.SmallCoreNativeSpecialDispatch
public import BHPT.SmallCoreGiantPivotPayment

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding
variable {G : Graph v} {H H' : Graph w} {fixed low live : List (Fin v)}

def exposedName (f : PartialEmbedding G H live) (e : Edge v) : Orientation.Arc w :=
  Orientation.name (f.image e.low,f.image e.high)

theorem payment_exposed (f : PartialEmbedding G H live) (owner : Edge v → Bool) :
    (f.payment owner).map Subtype.val = (ownedSource G live owner).map f.exposedName := by
  let L := ownedSource G live owner
  change (L.attach.map f.transport).map Subtype.val = L.map f.exposedName
  calc
    _ = (L.attach.map Subtype.val).map f.exposedName := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left (fun _ _ => Leaf.name_ofDistinct _)
    _ = _ := by rw [List.attach_map_subtype_val]

theorem seed_exposed (f : PartialEmbedding G H live) :
    f.seedEdges.map Subtype.val = (G.induce live).edges.map f.exposedName := by
  rw [seedEdges,payment_exposed]
  rw [ownedSource,List.filter_eq_self.mpr (fun _ _ => rfl)]

/-- Align chronologically separated seed and forest debits with the
single live-vertex frame, preserving all edge multiplicities. -/
theorem seed_low_permutation (s : PartialEmbedding G H fixed)
    (f : PartialEmbedding G H' (low++fixed))
    (stable : ∀ x∈fixed, f.image x=s.image x)
    (apart : ∀ x∈fixed,x∉low) :
    ((s.seedEdges++f.lowPayment).map Subtype.val).Perm (f.seedEdges.map Subtype.val) := by
  have same : (G.induce fixed).edges.map s.exposedName =
      (G.induce fixed).edges.map f.exposedName := by
    apply List.map_congr_left
    intro e em
    obtain ⟨_,hl,hh⟩ := (G.mem_induce _ _).mp em
    rw [exposedName,exposedName,stable _ hl,stable _ hh]
  have rest : (G.induce (low++fixed)).edges.filter (fun e => !lowOwner low e) =
      (G.induce fixed).edges := by
    unfold Graph.induce
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases a : e.low∈low
    · have out : e.low∉fixed := fun h => apart _ h a
      simp [lowOwner,a,out]
    by_cases b : e.high∈low
    · have out : e.high∉fixed := fun h => apart _ h b
      simp [lowOwner,b,out]
    simp [lowOwner,a,b]
  have both := List.filter_append_perm (lowOwner low) (G.induce (low++fixed)).edges
  rw [rest] at both
  rw [List.map_append,seed_exposed,same,lowPayment,payment_exposed,seed_exposed,
    ←List.map_append]
  exact (List.perm_append_comm.trans both).map _

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.Regular
open MultiLeaf

theorem NamedRoster.singleton {F : Family g} {T : Tree} {bill : List (Orientation.Arc w)}
    (i : Fin g) (eq : T=F i) (ok : Realizes T bill) : NamedRoster F [i] bill := by
  refine ⟨fun _ => bill,?_,?_⟩
  · intro j jm
    obtain rfl := List.mem_singleton.mp jm
    exact eq ▸ ok
  · simp

/-- A late guest can be either an original tree or an edge-exact wedge
representing several originals. The old vertex map and the literal unpaid
tips are kept together through all subsequent colorings. -/
structure LeafGroup (F : Family g) (w : Nat) where
  tree : Tree
  ids : List (Fin g)
  expand : ∀ {bill : List (Orientation.Arc w)}, Realizes tree bill → NamedRoster F ids bill
  frame : Frame tree (Edge.graphComplete w)

namespace LeafGroup
variable {F : Family g} {w : Nat} (L : List (LeafGroup F w))

abbrev family : Family L.length := fun i => (L.get i).tree
abbrev frames : Frames (family L) (Edge.graphComplete w) := fun i => (L.get i).frame
abbrev old (r : LeafGroup F w) := r.frame.placed.seedEdges

theorem flatten_rows (f : α → List β) (X : List α) :
    (List.finRange X.length).flatMap (fun i => f (X.get i)) = X.flatMap f := by
  have e : (List.finRange X.length).map X.get=X := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [←List.flatMap_map X.get f,e]

theorem old_exact :
    oldNames (frames L) = (L.flatMap old).map Subtype.val := by
  rw [List.map_flatMap,←flatten_rows]
  unfold oldNames Leaf.occurrences
  rw [List.filter_flatMap,List.map_flatMap]
  simp only [List.filter_map,List.map_map,old,PartialEmbedding.seed_exposed]
  rfl

theorem graft {E : List (Edge w)} {rows : List (Receipt (frames L))}
    (stock : StageStock (frames L) E rows)
    (all : ∀ i : Fin (tape (frames L)).length,i∈rows.map Prod.fst)
    (nd : (L.flatMap ids).Nodup) :
    NamedRoster F (L.flatMap ids)
      ((L.flatMap old).map Subtype.val++rows.map (receiptName (frames L))) := by
  obtain ⟨f,_,names,_⟩ := stock.graft_all _ all
  rw [old_exact,occurrence_bill] at names
  rw [←flatten_rows ids L] at nd
  have h := NamedRoster.of_blocks (xs:=List.finRange L.length)
    (fun i => (L.get i).ids) (fun i => TreeBill (L.get i).tree (f i)) nd
    (fun i _ => (L.get i).expand ⟨f i,rfl⟩)
  rw [flatten_rows] at h
  exact h.permute .rfl names

end LeafGroup
end BHPT.SmallCore.Regular
