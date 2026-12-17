module
public import BHPT.AtomOldRosterAlignment

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition
open PinMerge
variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)

def gatherSites (_D : AtomDecomposition F K) (s : (i : Fin g)→List (Fin (F i).order)) : List (FamilyAnchorSite F) :=
  (List.finRange g).flatMap fun i => (s i).map (Sigma.mk i)

theorem gather_sites_mem {s : (i : Fin g)→List (Fin (F i).order)} {i x} :
    (⟨i,x⟩ : FamilyAnchorSite F)∈gatherSites D s ↔ x∈s i := by
  constructor
  · intro m
    obtain ⟨j,_,t⟩ := List.mem_flatMap.mp m
    obtain ⟨y,a,e⟩ := List.mem_map.mp t
    cases e
    exact a
  · intro m
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,m,rfl⟩⟩

theorem gather_sites_nd (s : (i : Fin g)→List (Fin (F i).order)) (nd : ∀ i,(s i).Nodup) :
    (gatherSites D s).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun _ _ ne e => by cases e; exact ne rfl) (nd i)
  · apply (List.nodup_finRange g).imp
    intro i j ne x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst eq)

def hubSites := gatherSites D (fun i => (D i).hubs)
def nonhubSites := gatherSites D (fun i => (D i).nonhubIDs)

def request (a : FamilyAnchorSite F) : HubRequest g := (a.1,((D a.1).pins a.2).length)

def heavyFirst : List (FamilyAnchorSite F) :=
  (D.hubSites).mergeSort fun a b => decide ((D.request b).2≤(D.request a).2)

theorem heavy_first_perm : D.heavyFirst.Perm D.hubSites := List.mergeSort_perm ..

theorem heavy_first_sorted : (D.heavyFirst.map D.request).Pairwise (fun a b => b.2≤a.2) := by
  have h : D.heavyFirst.Pairwise (fun a b => decide ((D.request b).2≤(D.request a).2)=true) :=
    List.pairwise_mergeSort (by intro a b c s t; exact decide_eq_true (Nat.le_trans (of_decide_eq_true t) (of_decide_eq_true s)))
      (by intro a b; rw [Bool.or_eq_true]; rcases Nat.le_total (D.request b).2 (D.request a).2 with h|h
          · exact .inl (decide_eq_true h)
          · exact .inr (decide_eq_true h)) _
  exact List.Pairwise.map _ (fun _ _ h => of_decide_eq_true h) h

theorem heavy_first_mem {i x} : (⟨i,x⟩ : FamilyAnchorSite F)∈D.heavyFirst ↔ x∈(D i).hubs :=
  (D.heavy_first_perm.mem_iff).trans (D.gather_sites_mem)

theorem nonhub_sites_mem {i x} : (⟨i,x⟩ : FamilyAnchorSite F)∈D.nonhubSites ↔ x∈(D i).nonhubIDs :=
  D.gather_sites_mem

/-- The source-to-physical roster built from two actual complete
histories. No assumption about an arbitrary source permutation is
needed: the recorded request order is exactly the sorted source list. -/
structure Scaffold (D : AtomDecomposition F K) (v : Nat) where
  valid : D.Sound
  hub : List (HubPlacement v g)
  skel : List (HubPlacement v g)
  bound : SkeletonPlan hub (D.nonhubSites.map Sigma.fst)
  hubRun : GreedyHubRun hubAdmissionList [] (D.heavyFirst.map D.request) hub
  skelRun : SkeletonRun bound (D.nonhubSites.map Sigma.fst) [] skel
  filler : Fin v

namespace Scaffold
variable {D} (A : D.Scaffold v)

theorem hub_names : D.heavyFirst.map D.request=A.hub.reverse.map (fun h => (h.guest,h.pins)) := by
  simpa only [List.reverse_nil,List.map_nil,List.nil_append] using A.hubRun.request_chronology.symm

theorem skel_names : D.nonhubSites.map Sigma.fst=A.skel.reverse.map HubPlacement.guest := by
  simpa only [List.reverse_nil,List.map_nil,List.nil_append] using A.skelRun.guest_chronology.symm

theorem hub_len : D.heavyFirst.length=A.hub.reverse.length := by
  simpa only [List.length_map] using congrArg List.length A.hub_names

theorem skel_len : D.nonhubSites.length=A.skel.reverse.length := by
  simpa only [List.length_map] using congrArg List.length A.skel_names

def hubAt (a : {s : FamilyAnchorSite F // s∈D.heavyFirst}) : HubPlacement v g :=
  Alignment.take A.hub_len a

def nonhubAt (a : {s : FamilyAnchorSite F // s∈D.nonhubSites}) : HubPlacement v g :=
  Alignment.take A.skel_len a

theorem hub_at_key (x : {s : FamilyAnchorSite F // s∈D.heavyFirst}) :
    ((A.hubAt x).guest,(A.hubAt x).pins)=D.request x.val :=
  Alignment.aligned D.request _ A.hub_names x

theorem nonhub_at_guest (x : {s : FamilyAnchorSite F // s∈D.nonhubSites}) :
    (A.nonhubAt x).guest=x.val.1 := Alignment.aligned Sigma.fst _ A.skel_names x

theorem hub_at_mem (x : {s : FamilyAnchorSite F // s∈D.heavyFirst}) : A.hubAt x∈A.hub := by
  simpa only [hubAt,List.mem_reverse] using Alignment.take_mem A.hub_len x

theorem nonhub_at_mem (x : {s : FamilyAnchorSite F // s∈D.nonhubSites}) : A.nonhubAt x∈A.skel := by
  simpa only [nonhubAt,List.mem_reverse] using Alignment.take_mem A.skel_len x

theorem hub_key_nd : (A.hub.map hubKey).Nodup := A.hubRun.key_nodup (by simp)
theorem skel_key_nd : (A.skel.map hubKey).Nodup := A.skelRun.nonhubs_nodup A.hub_key_nd

def label (i : Fin g) (x : Fin (F i).order) : Fin v :=
  if h : x∈(D i).hubs then (A.hubAt ⟨⟨i,x⟩,D.heavy_first_mem.mpr h⟩).site else
  if h : x∈(D i).nonhubIDs then (A.nonhubAt ⟨⟨i,x⟩,D.nonhub_sites_mem.mpr h⟩).site else
  A.filler

theorem label_hub {i x} (h : x∈(D i).hubs) :
    A.label i x=(A.hubAt ⟨⟨i,x⟩,D.heavy_first_mem.mpr h⟩).site := by
  simp [label,h]

theorem label_nonhub {i x} (h : x∈(D i).nonhubIDs) :
    A.label i x=(A.nonhubAt ⟨⟨i,x⟩,D.nonhub_sites_mem.mpr h⟩).site := by
  have m := of_decide_eq_true (List.mem_filter.mp h).2
  simp [label,h,m]

theorem home_hub {i x} (h : x∈(D i).hubs) :
    rosterHome A.hub i (A.label i x) := by
  let b := A.hubAt ⟨⟨i,x⟩,D.heavy_first_mem.mpr h⟩
  exact ⟨b,A.hub_at_mem _,congrArg Prod.fst (A.hub_at_key _),(A.label_hub h).symm⟩

theorem home_nonhub {i x} (h : x∈(D i).nonhubIDs) :
    rosterHome A.skel i (A.label i x) := by
  exact ⟨_,A.nonhub_at_mem _,A.nonhub_at_guest _ ,(A.label_nonhub h).symm⟩

theorem home_all {i x} (h : x∈(D i).skeleton) :
    rosterHome (A.hub++A.skel) i (A.label i x) := by
  by_cases m : x∈(D i).hubs
  · exact fixed_home_in_union (A.home_hub m)
  · exact new_home_in_union (A.home_nonhub (List.mem_filter.mpr ⟨h,decide_eq_true m⟩))

theorem label_inj (i : Fin g) {x y : Fin (F i).order}
    (sx : x∈(D i).skeleton) (sy : y∈(D i).skeleton) (eq : A.label i x=A.label i y) : x=y := by
  by_cases hx : x∈(D i).hubs <;> by_cases hy : y∈(D i).hubs
  · let a : {s : FamilyAnchorSite F // s∈D.heavyFirst} := ⟨⟨i,x⟩,D.heavy_first_mem.mpr hx⟩
    let b : {s : FamilyAnchorSite F // s∈D.heavyFirst} := ⟨⟨i,y⟩,D.heavy_first_mem.mpr hy⟩
    have guest : (A.hubAt a).guest=(A.hubAt b).guest :=
      (congrArg Prod.fst (A.hub_at_key a)).trans (congrArg Prod.fst (A.hub_at_key b)).symm
    have site : (A.hubAt a).site=(A.hubAt b).site :=
      (A.label_hub hx).symm.trans (eq.trans (A.label_hub hy))
    have nd : (A.hub.reverse.map hubKey).Nodup := by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr A.hub_key_nd
    have ab := Alignment.take_key_inj hubKey nd A.hub_len (Prod.ext guest site)
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ab)).2
  · have n := A.home_nonhub (List.mem_filter.mpr ⟨sy,decide_eq_true hy⟩)
    have nb := A.skelRun.new_is_not_fixed (by intro _ _ m; simp [rosterHome] at m)
    exact False.elim (nb _ _ n (eq ▸ A.home_hub hx))
  · have n := A.home_nonhub (List.mem_filter.mpr ⟨sx,decide_eq_true hx⟩)
    have nb := A.skelRun.new_is_not_fixed (by intro _ _ m; simp [rosterHome] at m)
    exact False.elim (nb _ _ n (eq.symm ▸ A.home_hub hy))
  · let hx' : x∈(D i).nonhubIDs := List.mem_filter.mpr ⟨sx,decide_eq_true hx⟩
    let hy' : y∈(D i).nonhubIDs := List.mem_filter.mpr ⟨sy,decide_eq_true hy⟩
    let a : {s : FamilyAnchorSite F // s∈D.nonhubSites} := ⟨⟨i,x⟩,D.nonhub_sites_mem.mpr hx'⟩
    let b : {s : FamilyAnchorSite F // s∈D.nonhubSites} := ⟨⟨i,y⟩,D.nonhub_sites_mem.mpr hy'⟩
    have guest : (A.nonhubAt a).guest=(A.nonhubAt b).guest :=
      (A.nonhub_at_guest a).trans (A.nonhub_at_guest b).symm
    have site : (A.nonhubAt a).site=(A.nonhubAt b).site :=
      (A.label_nonhub hx').symm.trans (eq.trans (A.label_nonhub hy'))
    have nd : (A.skel.reverse.map hubKey).Nodup := by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr A.skel_key_nd
    have ab := Alignment.take_key_inj hubKey nd A.skel_len (Prod.ext guest site)
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ab)).2

def occupied (i : Fin g) : List (Fin v) := (D i).skeleton.map (A.label i)

theorem occupied_nd (i : Fin g) : (A.occupied i).Nodup :=
  List.pairwise_map.mpr ((A.valid i).skeleton_nodup _ |>.imp_of_mem
    (fun hx hy ne eq => ne (A.label_inj i hx hy eq)))

theorem nonhub_far {i x y} (h : x∈(D i).nonhubIDs) (m : y∈(D i).nonhubIDs) (ne : x≠y) :
    ¬Within (hubIncidence (rosterHome A.hub)) A.bound.radius (.inl (A.label i x)) (.inl (A.label i y)) :=
  A.skelRun.nonhub_far (by intro _ _ _ m; simp [rosterHome] at m) i _ _
    (A.home_nonhub h) (A.home_nonhub m) (fun eq => ne (A.label_inj i
      (List.mem_filter.mp h).1 (List.mem_filter.mp m).1 eq))

end Scaffold
end BHPT.AtomPrep.AtomDecomposition
