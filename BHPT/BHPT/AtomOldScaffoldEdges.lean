module
public import BHPT.AtomOldScaffold

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)

def IsSkeletonEdge (_A : D.Scaffold v) (o : Leaf.Occurrence F) : Prop :=
  o∈Leaf.occurrences F ∧ o.2.low∈(D o.1).skeleton ∧ o.2.high∈(D o.1).skeleton

def skeletonSource (_A : D.Scaffold v) : List (Leaf.Occurrence F) :=
  (Leaf.occurrences F).filter fun o => decide (o.2.low∈(D o.1).skeleton ∧ o.2.high∈(D o.1).skeleton)

theorem skeleton_source_mem {o : Leaf.Occurrence F} :
    o∈A.skeletonSource↔A.IsSkeletonEdge o := by simp [skeletonSource,IsSkeletonEdge]

theorem skeleton_source_nd : A.skeletonSource.Nodup :=
  (Leaf.occurrences_unique F).filter _

theorem hub_noncopair : UniqueGuestPairs (A.hub++A.skel) :=
  A.skelRun.unique_combined_pairs (A.hubRun.unique_pairs (by simp [UniqueGuestPairs,guestSites]))

theorem skeleton_names_unique (o p : Leaf.Occurrence F) (om : A.IsSkeletonEdge o) (pm : A.IsSkeletonEdge p)
    (same : AtomDecomposition.name A.label o=AtomDecomposition.name A.label p) : o=p := by
  obtain ⟨i,e⟩ := o
  obtain ⟨j,f⟩ := p
  have sameSide := Leaf.sorted_name_inj same
  by_cases ij : i=j
  · subst j
    rcases sameSide with ⟨a,b⟩|⟨a,b⟩
    · exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext
        (A.label_inj i om.2.1 pm.2.1 a) (A.label_inj i om.2.2 pm.2.2 b)))
    · have x := A.label_inj i om.2.1 pm.2.2 a
      have y := A.label_inj i om.2.2 pm.2.1 b
      have h₁ := e.property
      have h₂ := f.property
      change e.low.val<e.high.val at h₁
      change f.low.val<f.high.val at h₂
      rw [x,y] at h₁
      exact False.elim (Nat.lt_asymm h₁ h₂)
  · exfalso
    have ne : A.label i e.low≠A.label i e.high := fun h =>
      e.low_ne_high (A.label_inj i om.2.1 om.2.2 h)
    have ea := (roster_home_iff_sites ..).mp (A.home_all om.2.1)
    have eb := (roster_home_iff_sites ..).mp (A.home_all om.2.2)
    have fa := (roster_home_iff_sites ..).mp (A.home_all pm.2.1)
    have fb := (roster_home_iff_sites ..).mp (A.home_all pm.2.2)
    rcases sameSide with ⟨a,b⟩|⟨a,b⟩
    · exact A.hub_noncopair i j _ _ ij ne ea eb (a.symm ▸ fa) (b.symm ▸ fb)
    · exact A.hub_noncopair i j _ _ ij ne ea eb (a.symm ▸ fb) (b.symm ▸ fa)

def skeletonInstall (o : {o : Leaf.Occurrence F // o∈A.skeletonSource}) : Edge v :=
  Edge.ofDistinct (A.label o.val.1 o.val.2.low) (A.label o.val.1 o.val.2.high)
    (fun eq => o.val.2.low_ne_high (A.label_inj o.val.1
      (A.skeleton_source_mem.mp o.property).2.1 (A.skeleton_source_mem.mp o.property).2.2 eq))

theorem skeleton_install_name (o : {o : Leaf.Occurrence F // o∈A.skeletonSource}) :
    (A.skeletonInstall o).val=AtomDecomposition.name A.label o.val :=
  Leaf.name_ofDistinct _

def skeletonBook : List (Leaf.Occurrence F×Edge v) :=
  A.skeletonSource.attach.map fun o => (o.val,A.skeletonInstall o)

def skeletonEdges : List (Edge v) := A.skeletonBook.map Prod.snd

theorem skeleton_edges_nd : A.skeletonEdges.Nodup := by
  unfold skeletonEdges skeletonBook
  rw [List.map_map]
  apply List.pairwise_map.mpr
  refine (Decomp.attach_nd A.skeleton_source_nd).imp ?_
  intro o p ne e
  have v := congrArg Subtype.val e
  change (A.skeletonInstall o).val=(A.skeletonInstall p).val at v
  rw [A.skeleton_install_name,A.skeleton_install_name] at v
  exact ne (Subtype.ext (A.skeleton_names_unique o.val p.val (A.skeleton_source_mem.mp o.property)
    (A.skeleton_source_mem.mp p.property) v))

theorem skeleton_covers {o : Leaf.Occurrence F} (m : A.IsSkeletonEdge o) :
    ∃ e,(o,e)∈A.skeletonBook ∧ e.val=AtomDecomposition.name A.label o := by
  let p := (⟨o,A.skeleton_source_mem.mpr m⟩ : {o : Leaf.Occurrence F // o∈A.skeletonSource})
  exact ⟨A.skeletonInstall p,List.mem_map.mpr ⟨p,List.mem_attach _ _,rfl⟩,A.skeleton_install_name p⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
