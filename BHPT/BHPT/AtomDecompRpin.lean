module
public import BHPT.AtomOldPinBook

@[expose] public section

/-! The real pin roster exhausts precisely the original pin sites.
The permutation holds before drawing any of the actual pin labels.
Allocation-indexed forms are retained for the payment interface. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

noncomputable def pinSite (h : A.HostHub) (j : Fin h.val.pins) : FamilyAnchorSite F :=
  ⟨(A.originalHub h).val.1,A.pinOf h j⟩

theorem pin_site_label (h : A.HostHub) (j : Fin h.val.pins) :
    A.oldLabel O (A.pinSite h j).1 (A.pinSite h j).2=(O.assigned h j).tip :=
  A.pin_of_label O h j

theorem pin_site_original (h : A.HostHub) (j : Fin h.val.pins) :
    (A.pinSite h j).2∈((D (A.pinSite h j).1).hubs.flatMap (D (A.pinSite h j).1).pins) :=
  List.mem_flatMap.mpr ⟨(A.originalHub h).val.2,D.heavy_first_mem.mp (A.originalHub h).property,A.pin_of_mem h j⟩

theorem pin_site_guest (h : A.HostHub) (j : Fin h.val.pins) :
    (O.assigned h j).guest=(A.pinSite h j).1 := by
  have e := A.hostHub_guest (A.originalHub h)
  rw [A.original_hub_host] at e
  exact (O.guest h j).trans e

def Owns (s : FamilyAnchorSite F) (h : A.HostHub) (j : Nat) : Prop :=
  ∃ k : Fin (F s.1).order, ∃ m : s.2∈(D s.1).pins k,
    A.hostHub (A.hubOf m)=h ∧ (A.pinIndex m).val=j

theorem owns_pin (h : A.HostHub) (j : Fin h.val.pins) : A.Owns (A.pinSite h j) h j.val :=
  ⟨_,A.pin_of_mem h j,(congrArg A.hostHub (A.pin_source_hub h j)).trans
    (A.original_hub_host h),A.pin_index_exact h j⟩

theorem owner_unique {s : FamilyAnchorSite F} {h k : A.HostHub} {i j : Nat}
    (a : A.Owns s h i) (b : A.Owns s k j) : h=k ∧ i=j := by
  obtain ⟨x,m,rfl,rfl⟩ := a
  obtain ⟨y,n,rfl,rfl⟩ := b
  have e := A.pins_owner_unique m n
  subst y
  exact ⟨rfl,rfl⟩

theorem pin_site_unique {h k : A.HostHub} {j : Fin h.val.pins} {l : Fin k.val.pins}
    (e : A.pinSite h j=A.pinSite k l) : h=k ∧ j.val=l.val :=
  A.owner_unique (A.owns_pin h j) (e.symm ▸ A.owns_pin k l)

theorem same_pin_site (_O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    {h k : A.HostHub} {j : Fin h.val.pins} {l : Fin k.val.pins}
    (e : A.pinSite h j=A.pinSite k l) : h=k ∧ j.val=l.val := A.pin_site_unique e

theorem pin_site_at (h : A.HostHub) (j : Fin h.val.pins)
    (t : HubID (D:=D)) (id : A.originalHub h=t)
    (e : h.val.pins=((D t.val.1).pins t.val.2).length) :
    A.pinSite h j=⟨t.val.1,((D t.val.1).pins t.val.2).get (Fin.cast e j)⟩ := by
  subst t
  rfl

theorem pin_site_inv {i : Fin g} {h x : Fin (F i).order} (m : x∈(D i).pins h) :
    A.pinSite (A.hostHub (A.hubOf m)) (A.pinIndex m)=⟨i,x⟩ := by
  rw [A.pin_site_at _ _ (A.hubOf m) (A.host_hub_original _) (A.hostHub_pins _)]
  exact congrArg (Sigma.mk i)
    (Alignment.at_index (L:=(D i).pins h) ⟨x,m⟩)

noncomputable def pinSiteRoster : List (FamilyAnchorSite F) :=
  A.hub.attach.flatMap fun h => (List.finRange h.val.pins).map (A.pinSite h)

theorem original_pin_nodup : (A.pinSiteRoster).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    exact List.Pairwise.map _ (fun _ _ ne same => ne (Fin.ext ((A.pin_site_unique same).2)))
      (List.nodup_finRange _)
  · have names : A.hub.Nodup :=
      List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
        (fun _ _ ne e => ne (congrArg _ e)) A.hub_key_nd
    have n : A.hub.attach.Nodup :=
      List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
        (fun _ _ ne e => ne (congrArg _ e)) (by rw [List.attach_map_subtype_val]; exact names)
    apply n.imp
    intro h k ne u m w n eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp n
    exact ne (A.pin_site_unique eq).1

theorem pin_site_roster_nodup (_O : ActualHubAllocation A.hub (A.actualPinPool Z r)) :
    (A.pinSiteRoster).Nodup := A.original_pin_nodup

theorem original_pin_perm :
    A.pinSiteRoster.Perm (D.gatherSites (fun i => (D i).hubs.flatMap (D i).pins)) := by
  apply (List.perm_ext_iff_of_nodup A.original_pin_nodup (D.gather_sites_nd _ (fun i =>
    (List.nodup_append.mp ((A.valid i).old_nodup (D i))).2.1))).mpr
  rintro ⟨i,x⟩
  rw [D.gather_sites_mem]
  constructor
  · intro m
    obtain ⟨h,_,b⟩ := List.mem_flatMap.mp m
    obtain ⟨j,_,e⟩ := List.mem_map.mp b
    have f : ∀ s : FamilyAnchorSite F,A.pinSite h j=s→s.2∈((D s.1).hubs.flatMap (D s.1).pins) := by
      rintro _ rfl
      exact A.pin_site_original h j
    exact f _ e
  · intro m
    obtain ⟨h,_,pin⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨_,List.mem_attach _ _,List.mem_map.mpr
      ⟨_,List.mem_finRange _,A.pin_site_inv pin⟩⟩

theorem pin_site_perm (_O : ActualHubAllocation A.hub (A.actualPinPool Z r)) :
    A.pinSiteRoster.Perm (D.gatherSites (fun i => (D i).hubs.flatMap (D i).pins)) :=
  A.original_pin_perm

end BHPT.AtomPrep.AtomDecomposition.Scaffold
