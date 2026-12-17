module
public import BHPT.AtomOldScaffoldEdges

@[expose] public section

/-! Recover original free-pin IDs from the actual allocated hub
copies. A pin source and its physical edge are two views of the
same occurrence, not independent packing witnesses. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)

abbrev HubID := {s : FamilyAnchorSite F // s∈D.heavyFirst}
abbrev HostHub := {h : HubPlacement v g // h∈A.hub}

def hostHub (h : HubID (D:=D)) : A.HostHub := ⟨A.hubAt h,A.hub_at_mem h⟩

theorem hostHub_guest (h : HubID (D:=D)) : (A.hostHub h).val.guest=h.val.1 :=
  congrArg Prod.fst (A.hub_at_key h)

theorem hostHub_pins (h : HubID (D:=D)) : (A.hostHub h).val.pins=((D h.val.1).pins h.val.2).length :=
  congrArg Prod.snd (A.hub_at_key h)

theorem hostHub_image (h : HubID (D:=D)) : (A.hostHub h).val.site=A.label h.val.1 h.val.2 :=
  (A.label_hub (D.heavy_first_mem.mp h.property)).symm

theorem hub_id_inj {h k : HubID (D:=D)} (eq : A.hostHub h=A.hostHub k) : h=k := by
  have nd : (A.hub.reverse.map hubKey).Nodup := by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr A.hub_key_nd
  exact Alignment.take_key_inj hubKey nd A.hub_len (congrArg (fun a => hubKey a.val) eq)

include A in
theorem hub_ids_nd : D.heavyFirst.Nodup := by
  apply D.heavy_first_perm.nodup_iff.mpr
  exact D.gather_sites_nd (fun i => (D i).hubs) (fun i => (A.valid i).hubsDistinct)

theorem host_hub_surj (h : A.HostHub) : ∃ r : HubID (D:=D),A.hostHub r=h := by
  have placed : h.val∈A.hub.reverse := by simpa only [List.mem_reverse] using h.property
  obtain ⟨r,m⟩ := Alignment.take_exhausts A.hub_len A.hub_ids_nd placed
  exact ⟨r,Subtype.ext m⟩

noncomputable def originalHub (h : A.HostHub) : HubID (D:=D) :=
  Classical.choose (A.host_hub_surj h)

theorem original_hub_host (h : A.HostHub) : A.hostHub (A.originalHub h)=h :=
  Classical.choose_spec (A.host_hub_surj h)

theorem host_hub_original (h : HubID (D:=D)) : A.originalHub (A.hostHub h)=h :=
  A.hub_id_inj (A.original_hub_host (A.hostHub h))

include A in
theorem pins_nd {i : Fin g} {h} (m : h∈(D i).hubs) : ((D i).pins h).Nodup := by
  have out := (List.nodup_append.mp ((A.valid i).old_nodup (D i))).2.1
  exact (List.pairwise_flatMap.mp out).1 h m

include A in
theorem pins_owner_unique {i : Fin g} {h k x}
    (hm : x∈(D i).pins h) (km : x∈(D i).pins k) : h=k := by
  obtain ⟨kh,_,adj⟩ := ((A.valid i).pinsExact k x).mp km
  have old : k∈(D i).old := List.mem_append_left _ ((A.valid i).hubsInside kh)
  exact ((A.valid i).pinsPendant h x hm k old ((F i).graph.adj_symm adj)).symm

theorem old_is_pin (_A : D.Scaffold v) {i : Fin g} {x} (m : x∈(D i).old) (h : x∉(D i).skeleton) :
    ∃ p,x∈(D i).pins p := by
  rcases List.mem_append.mp m with sk|pin
  · exact False.elim (h sk)
  · obtain ⟨p,_,q⟩ := List.mem_flatMap.mp pin
    exact ⟨p,q⟩

include A in
theorem pin_is_old {i : Fin g} {h x} (p : x∈(D i).pins h) : x∈(D i).old :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨h,(((A.valid i).pinsExact _ _).mp p).1,p⟩)

def hubOf {i : Fin g} {x h} (p : x∈(D i).pins h) : HubID (D:=D) :=
  ⟨⟨i,h⟩,D.heavy_first_mem.mpr (((A.valid i).pinsExact _ _).mp p).1⟩

def pinIndex {i : Fin g} {x h} (p : x∈(D i).pins h) : Fin (A.hostHub (A.hubOf p)).val.pins :=
  Fin.cast (A.hostHub_pins (A.hubOf p)).symm (Alignment.index ⟨x,p⟩)

noncomputable def pinOf (h : A.HostHub) (j : Fin h.val.pins) : Fin (F (A.originalHub h).val.1).order :=
  let b := A.originalHub h
  let e : h.val.pins=((D b.val.1).pins b.val.2).length :=
    (congrArg (fun q : A.HostHub => q.val.pins) (A.original_hub_host h)).symm.trans (A.hostHub_pins b)
  ((D b.val.1).pins b.val.2).get (Fin.cast e j)

theorem pin_of_mem (h : A.HostHub) (j : Fin h.val.pins) :
    A.pinOf h j∈(D (A.originalHub h).val.1).pins (A.originalHub h).val.2 :=
  List.get_mem _ _

def actualPinPool (Z : List (Fin v)) (r : Nat) :=
  actualPinMask A.hub A.skeletonEdges A.occupied Z r

variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

def pinHost {i : Fin g} {x h} (p : x∈(D i).pins h) : Fin v :=
  (O.assigned (A.hostHub (A.hubOf p)) (A.pinIndex p)).tip

noncomputable def oldLabel (i : Fin g) (x : Fin (F i).order) : Fin v := by
  classical
  exact if x∈(D i).skeleton then A.label i x else
    if p : ∃ h,x∈(D i).pins h then A.pinHost O (Classical.choose_spec p) else A.filler

theorem label_keeps_scaffold {i : Fin g} {x} (m : x∈(D i).skeleton) :
    A.oldLabel O i x=A.label i x := by simp [oldLabel,m]

theorem label_pin {i : Fin g} {x h} (p : x∈(D i).pins h) :
    A.oldLabel O i x=A.pinHost O p := by
  have outside := (((A.valid i).pinsExact _ _).mp p).2.1
  let ex : ∃ k,x∈(D i).pins k := ⟨h,p⟩
  have eq : Classical.choose ex=h := A.pins_owner_unique (Classical.choose_spec ex) p
  unfold oldLabel
  rw [ite_eq_right outside,dite_eq_left ex]
  have same (u w : Fin (F i).order) (a : x∈(D i).pins u) (b : x∈(D i).pins w)
      (e : u=w) : A.pinHost O a=A.pinHost O b := by
    subst w
    rfl
  exact same _ _ (Classical.choose_spec ex) p eq

theorem pin_host_guest {i : Fin g} {x h} (p : x∈(D i).pins h) :
    (O.assigned _ (A.pinIndex p)).guest=i :=
  (O.guest _ _).trans (A.hostHub_guest (A.hubOf p))

theorem pin_host_avoids_skeleton {i : Fin g} {x h} (p : x∈(D i).pins h) :
    A.pinHost O p∉A.occupied i := by
  have t := (O.guard_safe A.skeletonEdges A.occupied Z r _ (A.pinIndex p)).1
  rw [A.hostHub_guest (A.hubOf p)] at t
  exact t

theorem pins_injective {i : Fin g} {x y h k} (xp : x∈(D i).pins h) (yp : y∈(D i).pins k)
    (equal : A.pinHost O xp=A.pinHost O yp) : x=y := by
  have hostSame : (A.hostHub (A.hubOf xp)).val=(A.hostHub (A.hubOf yp)).val := by
    apply Classical.byContradiction
    intro e
    exact O.slot_free _ _ (A.pinIndex xp) (A.pinIndex yp) (.inl e)
      ⟨(A.pin_host_guest O xp).trans (A.pin_host_guest O yp).symm,equal⟩
  have eq : A.hostHub (A.hubOf xp)=A.hostHub (A.hubOf yp) := Subtype.ext hostSame
  have id := A.hub_id_inj eq
  have hk : h=k := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val id)).2
  subst k
  have idx : (A.pinIndex xp).val=(A.pinIndex yp).val := by
    by_cases e : (A.pinIndex xp).val=(A.pinIndex yp).val
    · exact e
    · exact False.elim (O.slot_free _ _ _ _ (.inr e)
        ⟨(A.pin_host_guest O xp).trans (A.pin_host_guest O yp).symm,equal⟩)
  have eqidx : Alignment.index (L:=(D i).pins h) ⟨x,xp⟩=
      Alignment.index (L:=(D i).pins h) ⟨y,yp⟩ := Fin.ext idx
  exact congrArg Subtype.val (Alignment.index_inj eqidx)

theorem old_label_inj (i : Fin g) {x y : Fin (F i).order} (xm : x∈(D i).old) (ym : y∈(D i).old)
    (eq : A.oldLabel O i x=A.oldLabel O i y) : x=y := by
  by_cases hx : x∈(D i).skeleton <;> by_cases hy : y∈(D i).skeleton
  · exact A.label_inj i hx hy (by rwa [A.label_keeps_scaffold O hx,A.label_keeps_scaffold O hy] at eq)
  · obtain ⟨h,yp⟩ := A.old_is_pin ym hy
    rw [A.label_keeps_scaffold O hx,A.label_pin O yp] at eq
    exact False.elim (A.pin_host_avoids_skeleton O yp
      (List.mem_map.mpr ⟨x,hx,eq⟩))
  · obtain ⟨h,xp⟩ := A.old_is_pin xm hx
    rw [A.label_pin O xp,A.label_keeps_scaffold O hy] at eq
    exact False.elim (A.pin_host_avoids_skeleton O xp
      (List.mem_map.mpr ⟨y,hy,eq.symm⟩))
  · obtain ⟨h,xp⟩ := A.old_is_pin xm hx
    obtain ⟨k,yp⟩ := A.old_is_pin ym hy
    exact A.pins_injective O xp yp (by rwa [A.label_pin O xp,A.label_pin O yp] at eq)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
