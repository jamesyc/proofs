module
public import BHPT.AtomDecompGanchor

@[expose] public section

namespace BHPT.AtomPrep.Decomp

/-- The parity parents are skeleton seeds, not designated hubs.
Neither their degrees nor their off-hull branches need a pin floor. -/
structure Forced (T : Tree) (K : Nat) where
  seeds : List (Fin T.order)
  small : seeds.length≤2
  root : Fin T.order
  hubCut : Nat
  lowCut : Nat
  sizeCuts : (routes T root).Pruning (List.finRange T.order) K

namespace Forced
variable {T : Tree} {K : Nat} (D : Forced T K)

noncomputable abbrev R := routes T D.root
def H := aboveDegree T D.hubCut
def M := D.sizeCuts.marks ++ aboveDegree T D.lowCut

noncomputable def partition : Blocks T D.root K (D.R.seed_anchor D.H D.seeds D.root D.M) where
  closed := D.R.seed_anchor_closed _ _ _ _
  root := D.R.seed_root_anchor _ _ _ _
  pruning := D.sizeCuts
  marked := fun _ h => D.R.seed_marked_anchor _ _ _ _ (List.mem_append_left _ h)

noncomputable def topology : AnchorTopology T K where
  hubs := D.H
  skeleton := D.R.skel (D.seeds++D.H) D.root
  pins := D.R.seed_tips D.H D.seeds D.root
  newOrder := D.R.seed_order D.H D.seeds D.root D.M
  direct := D.R.seed_directs D.H D.seeds D.root D.M
  bridge := D.R.seed_bridges D.H D.seeds D.root D.M
  atoms := D.partition.jobs
  terminal := []
  parent := id

theorem anchor_mem {x} :
    x∈D.topology.anchors ↔ x∈D.R.seed_anchor D.H D.seeds D.root D.M :=
  D.R.seed_order_anchor D.H D.seeds D.root D.M

theorem span {x y} :
    D.topology.Spanned x y ↔ D.R.Span (D.R.seed_anchor D.H D.seeds D.root D.M) x y := by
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
  hubsInside := fun _ h => D.R.seed_hub D.H D.seeds D.root h
  anchorsDistinct := D.R.seed_anchor_nd _ _ _ _ (aboveDegree_nodup _ _)
  pinsExact := by
    intro h p
    rw [← link_iff D.root]
    exact D.R.seed_tips_iff _ _ _
  pinsPendant := fun _ _ h _ m e => D.R.seed_tip_pendant D.H D.seeds D.root h m ((link_iff D.root).mpr e)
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
  noOldSpan := fun _ a _ b s => D.R.seed_old_no_span _ _ _ _ a b (D.span.mp s)
  directExact := by
    intro x y
    rw [← link_iff D.root]
    exact mem_vertices
  bridgeExact := by intro x y; rw [D.span]; exact mem_vertices
  earlierDistinct := D.R.seed_prior_nd D.H D.seeds D.root D.M
  earlierSmall := D.R.seed_prior_bound D.H D.seeds D.root D.M
  meeting := by
    intro a h
    obtain ⟨xo,z,zo,c⟩ := D.R.seed_meeting_child D.H D.seeds D.root D.M h
    have direct : z∈D.R.seed_directs D.H D.seeds D.root D.M a := mem_vertices.mpr ⟨xo,.inl zo,.inr c⟩
    exact ⟨z,direct,D.R.seed_meeting_sides D.H D.seeds D.root D.M h (List.mem_append_left _ direct) zo⟩

theorem meeting_older : D.topology.MeetingOlder :=
  fun _ n _ h a => D.R.seed_meeting_sides D.H D.seeds D.root D.M n h a

theorem meeting_count :
    (D.topology.newOrder.filter fun a => decide (2≤(D.topology.earlier a).length)).length ≤
      D.topology.skeleton.length :=
  D.R.seed_meeting_budget D.H D.seeds D.root D.M

theorem seeded {x} (h : x∈D.seeds) : x∈D.topology.skeleton :=
  D.R.skel_of_hub (D.seeds++D.H) D.root (List.mem_append_left _ h)

theorem hub_iff {h} : h∈D.topology.hubs ↔ D.hubCut<T.graph.degree h := mem_aboveDegree

theorem skeleton_bound : D.topology.skeleton.length ≤ 4*(D.topology.hubs.length+3) := by
  have e := D.R.skel_bound (D.seeds++D.H) D.root
  rw [List.length_append] at e
  change (D.R.skel (D.seeds++D.H) D.root).length ≤ 4*(D.H.length+3)
  have := D.small
  omega

theorem new_bound : D.topology.newOrder.length ≤ 16*(D.topology.hubs.length+3) +
    2*(D.sizeCuts.marks.length+(aboveDegree T D.lowCut).length) := by
  have e := D.R.seed_extra_bound D.H D.seeds D.root D.M
  rw [M,List.length_append,List.length_append] at e
  change ((D.R.seed_extra D.H D.seeds D.root D.M).mergeSort D.R.byDepth).length ≤ 16*(D.H.length+3) + _
  rw [(List.mergeSort_perm _ _).length_eq, M]
  have := D.small
  omega

theorem prune_bound : (K+1)*D.sizeCuts.marks.length≤T.order := by
  simpa using D.sizeCuts.charge

theorem free_degree {B} (m : B∈D.topology.atoms) {x} (hx : x∈B.free) :
    T.graph.degree x ≤ D.lowCut := by
  have out := ((D.sound.freeCover x).mp ⟨B,m,hx⟩).1
  exact Nat.le_of_not_lt (fun h => out (D.anchor_mem.mpr (D.R.seed_marked_anchor D.H D.seeds D.root D.M
    (List.mem_append_right _ (mem_aboveDegree.mpr h)))))

theorem new_not_hub {x} (h : x∈D.topology.newOrder) : x∉D.topology.hubs :=
  D.R.seed_new_not_hub D.H D.seeds D.root D.M h

theorem new_degree {x} (h : x∈D.topology.newOrder) : T.graph.degree x≤D.hubCut :=
  Nat.le_of_not_lt (fun l => D.new_not_hub h (D.hub_iff.mpr l))

theorem pin_not_hub {x y} (h : x∈D.topology.pins y) : x∉D.topology.hubs :=
  fun m => ((D.sound.pinsExact _ _).mp h).2.1 (D.sound.hubsInside m)

theorem pin_degree {x y} (h : x∈D.topology.pins y) : T.graph.degree x≤D.hubCut :=
  Nat.le_of_not_lt (fun l => D.pin_not_hub h (D.hub_iff.mpr l))

theorem pin_lower {a} (ha : a∈D.topology.hubs)
    (l : 8*(D.topology.hubs.length+3)≤D.hubCut) :
    D.hubCut ≤ 2*(D.topology.pins a).length := by
  have h := D.sound.pin_cover _ ha
  have w := D.skeleton_bound
  have p := D.hub_iff.mp ha
  omega

theorem exceptional_bound :
    D.topology.exceptionalCharge ≤ D.hubCut * (8*(D.topology.hubs.length+3)) := by
  have len : D.topology.exceptions.length≤8*(D.topology.hubs.length+3) := by
    have a := D.skeleton_bound
    have b : D.topology.meetings.length ≤ D.topology.skeleton.length := D.meeting_count
    unfold AnchorTopology.exceptions
    rw [List.length_append]
    have c := List.length_filter_le (fun x => decide (x∉D.topology.hubs)) D.topology.skeleton
    omega
  refine Nat.le_trans (sum_bounded D.topology.exceptions T.graph.degree D.hubCut ?_)
    (Nat.mul_le_mul_left _ len)
  intro x m
  rcases List.mem_append.mp m with s|p
  · exact Nat.le_of_not_lt (fun h => of_decide_eq_true (List.mem_filter.mp s).2 (D.hub_iff.mpr h))
  · exact D.new_degree (List.mem_filter.mp p).1

theorem links_bound : D.topology.linkCount ≤ 2 * D.topology.newOrder.length :=
  D.sound.link_bound _


def base : Plan T K := ⟨D.root,D.hubCut,D.lowCut,D.sizeCuts⟩

def add (P : Plan T K) (E : List (Fin T.order)) (small : E.length≤2) : Forced T K :=
  ⟨E,small,P.root,P.hubCut,P.lowCut,P.sizeCuts⟩

theorem unchanged (empty : D.seeds=[]) : D.topology=D.base.topology := by
  cases D with
  | mk E s r a b p =>
    change E=[] at empty
    subst E
    rfl

end Forced
end BHPT.AtomPrep.Decomp
