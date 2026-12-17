module
public import BHPT.AtomDecompLinks
public import BHPT.AtomDecompJobs
public import BHPT.AtomDecompDyadic

@[expose] public section

namespace BHPT.AtomPrep.Decomp

/-- Actual threshold and size choices for one original guest. -/
structure Plan (T : Tree) (K : Nat) where
  root : Fin T.order
  hubCut : Nat
  lowCut : Nat
  sizeCuts : (routes T root).Pruning (List.finRange T.order) K

namespace Plan
variable {T : Tree} {K : Nat} (D : Plan T K)

noncomputable abbrev R := routes T D.root
def H := aboveDegree T D.hubCut
def M := D.sizeCuts.marks ++ aboveDegree T D.lowCut

noncomputable def partition : Blocks T D.root K (D.R.anchor D.H D.root D.M) where
  closed := D.R.anchor_closed _ _ _
  root := D.R.root_anchor _ _ _
  pruning := D.sizeCuts
  marked := fun _ h => D.R.marked_anchor _ _ _ (List.mem_append_left _ h)

noncomputable def topology : AnchorTopology T K where
  hubs := D.H
  skeleton := D.R.skel D.H D.root
  pins := D.R.tips D.H D.root
  newOrder := D.R.order D.H D.root D.M
  direct := D.R.directs D.H D.root D.M
  bridge := D.R.bridges D.H D.root D.M
  atoms := D.partition.jobs
  terminal := []
  parent := id

theorem anchor_mem {x} :
    x∈D.topology.anchors ↔ x∈D.R.anchor D.H D.root D.M :=
  D.R.order_anchor D.H D.root D.M

theorem span {x y} :
    D.topology.Spanned x y ↔ D.R.Span (D.R.anchor D.H D.root D.M) x y := by
  constructor
  · rintro ⟨e,B,h,u,v⟩
    obtain ⟨a,c,rfl⟩ := D.partition.mem_jobs h
    exact ⟨e,a,c,mem_vertices.mp u,mem_vertices.mp v⟩
  · rintro ⟨e,a,c,u,v⟩
    exact ⟨e,D.partition.job c,D.partition.job_mem c,mem_vertices.mpr u,mem_vertices.mpr v⟩

/-- The uncut topology is built, not postulated. Its slots form a
partition, every original boundary edge is retained and meets its atom
in a unique original vertex. -/
theorem sound : D.topology.Sound where
  hubsDistinct := aboveDegree_nodup T _
  hubsInside := fun _ h => D.R.skel_of_hub _ _ h
  anchorsDistinct := D.R.anchor_nd _ _ _ (aboveDegree_nodup _ _)
  pinsExact := by
    intro h p
    rw [← link_iff D.root]
    exact D.R.tips_iff _ _
  pinsPendant := fun _ _ h _ m e => D.R.tip_pendant D.H D.root h m ((link_iff D.root).mpr e)
  terminalsDistinct := List.nodup_nil
  terminalFree := by intro x hx; cases hx
  parentActive := by intro x hx; cases hx
  parentEdge := by intro x hx; cases hx
  parentOnly := by intro x hx; cases hx
  parentUnique := by intro x hx; cases hx
  atomsDistinct := D.partition.jobs_distinct
  freeCover := by
    intro x
    rw [D.anchor_mem]
    exact (D.partition.jobs_cover x).trans ⟨fun h => ⟨h,by simp [topology]⟩,And.left⟩
  freeUnique := D.partition.jobs_unique
  boundaryRole := fun _ h _ m => D.anchor_mem.mpr (D.partition.jobs_face h m)
  freeEdges := fun _ h _ m _ e _ => D.partition.jobs_edges h m e
  noOldSpan := fun _ a _ b s => D.R.old_no_span _ _ _ a b (D.span.mp s)
  directExact := by
    intro x y
    rw [← link_iff D.root]
    exact mem_vertices
  bridgeExact := by intro x y; rw [D.span]; exact mem_vertices
  earlierDistinct := D.R.prior_nd D.H D.root D.M
  earlierSmall := D.R.prior_bound D.H D.root D.M
  meeting := by
    intro a h
    obtain ⟨xo,z,zo,c⟩ := D.R.meeting_child D.H D.root D.M h
    have direct : z∈D.R.directs D.H D.root D.M a := mem_vertices.mpr ⟨xo,.inl zo,.inr c⟩
    exact ⟨z,direct,D.R.meeting_sides D.H D.root D.M h (List.mem_append_left _ direct) zo⟩

theorem meeting_older : D.topology.MeetingOlder :=
  fun _ n _ h a => D.R.meeting_sides D.H D.root D.M n h a

theorem meeting_count :
    (D.topology.newOrder.filter fun a => decide (2≤(D.topology.earlier a).length)).length ≤
      D.topology.skeleton.length :=
  D.R.meeting_budget D.H D.root D.M

theorem hub_iff {h} : h∈D.topology.hubs ↔ D.hubCut<T.graph.degree h := mem_aboveDegree

theorem skeleton_bound : D.topology.skeleton.length ≤ 4*(D.topology.hubs.length+1) :=
  D.R.skel_bound _ _

theorem new_bound : D.topology.newOrder.length ≤ 16*(D.topology.hubs.length+1) +
    2*(D.sizeCuts.marks.length+(aboveDegree T D.lowCut).length) := by
  have e := D.R.extra_bound D.H D.root D.M
  rw [M,List.length_append] at e
  change ((D.R.extra D.H D.root D.M).mergeSort D.R.byDepth).length ≤ 16*(D.H.length+1) + _
  rw [(List.mergeSort_perm _ _).length_eq]
  exact e

theorem prune_bound : (K+1)*D.sizeCuts.marks.length≤T.order := by
  simpa using D.sizeCuts.charge

theorem free_degree {B} (m : B∈D.topology.atoms) {x} (hx : x∈B.free) :
    T.graph.degree x ≤ D.lowCut := by
  have out := ((D.sound.freeCover x).mp ⟨B,m,hx⟩).1
  exact Nat.le_of_not_lt (fun h => out (D.anchor_mem.mpr (D.R.marked_anchor D.H D.root D.M
    (List.mem_append_right _ (mem_aboveDegree.mpr h)))))

theorem new_not_hub {x} (h : x∈D.topology.newOrder) : x∉D.topology.hubs :=
  D.R.new_not_hub D.H D.root D.M h

theorem new_degree {x} (h : x∈D.topology.newOrder) : T.graph.degree x≤D.hubCut :=
  Nat.le_of_not_lt (fun l => D.new_not_hub h (D.hub_iff.mpr l))

theorem pin_not_hub {x y} (h : x∈D.topology.pins y) : x∉D.topology.hubs :=
  fun m => ((D.sound.pinsExact _ _).mp h).2.1 (D.sound.hubsInside m)

theorem pin_degree {x y} (h : x∈D.topology.pins y) : T.graph.degree x≤D.hubCut :=
  Nat.le_of_not_lt (fun l => D.pin_not_hub h (D.hub_iff.mpr l))

end Plan
end BHPT.AtomPrep.Decomp
