module
public import BHPT.AtomRosterPinAllocation
public import BHPT.AtomAnchorKernel

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

/-- A literal list of old physical neighbors: one output for each
incident real skeleton edge, and no output for any nonincident edge. -/
def oldNeighbors (old : List (Edge v)) (x : Fin v) : List (Fin v) :=
  old.filterMap fun e => if x=e.low then some e.high else if x=e.high then some e.low else none

theorem old_neighbors_cover (old : List (Edge v)) (x y : Fin v) (ne : x≠y)
    (e : Edge.ofDistinct x y ne∈old) : y∈oldNeighbors old x := by
  apply List.mem_filterMap.mpr
  refine ⟨Edge.ofDistinct x y ne,e,?_⟩
  unfold Edge.ofDistinct
  by_cases l : x.val<y.val
  · simp [dite_eq_left l,Edge.low,Edge.high]
  · simp [dite_eq_right l,Edge.low,Edge.high,ne]

def exceptionalRosterGuest (H : List (HubPlacement v g)) (Z : List (Fin v)) (i : Fin g) : Bool :=
  H.any (fun h => decide (h.guest=i ∧ h.site∈Z))

theorem exceptional_guest_at_site (H : List (HubPlacement v g)) (Z : List (Fin v))
    {h : HubPlacement v g} (hh : h∈H) (z : h.site∈Z) :
    exceptionalRosterGuest H Z h.guest=true := by
  exact List.any_eq_true.mpr ⟨h,hh,decide_eq_true ⟨rfl,z⟩⟩

def ballHosts (H : List (HubPlacement v g)) (r : Nat) (i : Fin g) : List (Fin v) :=
  (walkBall (rosterIncidence H) r (.inr i)).filterMap (fun a => match a with
    | .inl x => some x
    | .inr _ => none)

theorem ball_hosts_cover (H : List (HubPlacement v g)) (r : Nat) (i : Fin g) (y : Fin v)
    (near : Within (hubIncidence (rosterHome H)) r (.inr i) (.inl y)) : y∈ballHosts H r i :=
  List.mem_filterMap.mpr ⟨.inl y,
    within_walk_ball (rosterIncidence H) (fun q => roster_incidence_coverage H q) r (.inr i) (.inl y) near,rfl⟩

theorem ball_hosts_card (H : List (HubPlacement v g)) (r D : Nat) (i : Fin g)
    (cap : ∀ x,(rosterIncidence H x).length≤D) :
    (ballHosts H r i).length≤(D+1)^r :=
  Nat.le_trans (List.length_filterMap_le ..) (walk_ball_length (rosterIncidence H) D cap r (.inr i))

def guardTargets (H : List (HubPlacement v g)) (old : List (Edge v)) (skeleton : Fin g→List (Fin v))
    (Z : List (Fin v)) (r : Nat) (h : HubPlacement v g) : List (Fin v) :=
  h.site::(skeleton h.guest ++ oldNeighbors old h.site ++ ballHosts H r h.guest ++
    if exceptionalRosterGuest H Z h.guest then Z else [])

def actualPinMask (H : List (HubPlacement v g)) (old : List (Edge v)) (skeleton : Fin g→List (Fin v))
    (Z : List (Fin v)) (r : Nat) (h : HubPlacement v g) (y : Fin v) : Bool :=
  decide (y∉guardTargets H old skeleton Z r h)

theorem actual_pin_mask_properties (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (h : HubPlacement v g) (y : Fin v) (pass : actualPinMask H old skeleton Z r h y=true) :
    ∃ ne : h.site≠y, y∉skeleton h.guest ∧ Edge.ofDistinct h.site y ne∉old ∧
      ¬Within (hubIncidence (rosterHome H)) r (.inr h.guest) (.inl y) ∧
      (exceptionalRosterGuest H Z h.guest=true→y∉Z) := by
  have raw := of_decide_eq_true pass
  have no : ¬(y=h.site ∨ y∈skeleton h.guest ∨ y∈oldNeighbors old h.site ∨
      y∈ballHosts H r h.guest ∨ y∈(if exceptionalRosterGuest H Z h.guest then Z else [])) := by
    simpa only [guardTargets,List.mem_cons,List.mem_append,or_assoc] using raw
  have ne : h.site≠y := fun p => no (.inl p.symm)
  refine ⟨ne,fun p => no (.inr (.inl p)),fun p => no (.inr (.inr (.inl (old_neighbors_cover _ _ _ ne p)))),
    fun p => no (.inr (.inr (.inr (.inl (ball_hosts_cover _ _ _ _ p))))),?_⟩
  intro a p
  exact no (.inr (.inr (.inr (.inr (by rwa [ite_eq_left a])))))

theorem actual_pin_mask_exception (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    {h : HubPlacement v g} (m : h∈H) {y : Fin v} (a : h.site∈Z) (b : y∈Z) :
    actualPinMask H old skeleton Z r h y=false := by
  cases e : actualPinMask H old skeleton Z r h y
  · rfl
  · obtain ⟨_,_,_,_,p⟩ := actual_pin_mask_properties H old skeleton Z r h y e
    exact False.elim (p (exceptional_guest_at_site H Z m a) b)

theorem guard_target_budget (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r D : Nat) (h : HubPlacement v g)
    (cap : ∀ x,(rosterIncidence H x).length≤D) :
    (guardTargets H old skeleton Z r h).length≤
      1+(skeleton h.guest).length+(oldNeighbors old h.site).length+(D+1)^r+Z.length := by
  have d := ball_hosts_card H r D h.guest cap
  have e : (if exceptionalRosterGuest H Z h.guest then Z else []).length≤Z.length := by
    split <;> simp
  unfold guardTargets
  simp only [List.length_cons,List.length_append]
  omega

theorem pin_reject_credit (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat) (h : HubPlacement v g) :
    anchorReject (actualPinMask H old skeleton Z r h)≤(guardTargets H old skeleton Z r h).length := by
  unfold anchorReject
  have c : (List.finRange v).filter (fun y => !(actualPinMask H old skeleton Z r h y)) ⊆
      guardTargets H old skeleton Z r h := by
    intro y m
    have e := (List.mem_filter.mp m).2
    simpa only [actualPinMask,Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] using e
  exact List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) c

end BHPT.AtomPrep.PinMerge
