module
public import BHPT.TerminalPinColumn

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble
variable {v g : Nat}

private theorem old_neighbors_flip (old : List (Edge v)) {x z : Fin v}
    (h : z∈oldNeighbors old x) : x∈oldNeighbors old z := by
  obtain ⟨e,m,q⟩ := List.mem_filterMap.mp h
  by_cases lo : x=e.low
  · rw [ite_eq_left lo] at q
    have hi := Option.some.inj q
    apply List.mem_filterMap.mpr
    refine ⟨e,m,?_⟩
    have ne : z≠e.low := fun a=>e.low_ne_high (a.symm.trans hi.symm)
    rw [ite_eq_right ne,ite_eq_left hi.symm,lo]
  · rw [ite_eq_right lo] at q
    by_cases hi : x=e.high
    · rw [ite_eq_left hi] at q
      have r := Option.some.inj q
      exact List.mem_filterMap.mpr ⟨e,m,by rw [ite_eq_left r.symm,hi]⟩
    · rw [ite_eq_right hi] at q
      cases q

private theorem length_flat_cap {α β : Type} (L : List α) (F : α→List β) (D : Nat)
    (len : ∀ a∈L,(F a).length≤D) : (L.flatMap F).length≤L.length*D := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have p := len a (List.mem_cons_self ..)
    have r := ih (fun a ha=>len a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem rosterIncidence_exact (H : List (HubPlacement v g)) {a b : Name v g}
    (m : b∈rosterIncidence H a) : hubIncidence (rosterHome H) a b := by
  cases a with
  | inl x =>
    change b∈(H.filter fun h=>decide (h.site=x)).map (fun h=>.inr h.guest) at m
    obtain ⟨h,hit,e⟩ := List.mem_map.mp m
    subst b
    exact ⟨h,(List.mem_filter.mp hit).1,rfl,of_decide_eq_true (List.mem_filter.mp hit).2⟩
  | inr i =>
    change b∈(H.filter fun h=>decide (h.guest=i)).map (fun h=>.inl h.site) at m
    obtain ⟨h,hit,e⟩ := List.mem_map.mp m
    subst b
    exact ⟨h,(List.mem_filter.mp hit).1,of_decide_eq_true (List.mem_filter.mp hit).2,rfl⟩

theorem walk_ball_sound {α : Type} {R : α→α→Prop} (G : α→List α)
    (ok : ∀ ⦃a b⦄,b∈G a→R a b) (r : Nat) {a b : α}
    (m : b∈walkBall G r a) : Within R r a b := by
  induction r generalizing a with
  | zero =>
    have e : b=a := List.mem_singleton.mp m
    subst b
    exact radius_self R 0 a
  | succ r ih =>
    obtain ⟨u,hu,ub⟩ := List.mem_flatMap.mp m
    obtain ⟨L,run,room⟩ := ih ub
    rcases List.mem_cons.mp hu with rfl|step
    · exact ⟨L,run,Nat.le_succ_of_le room⟩
    · exact ⟨u::L,⟨ok step,run⟩,Nat.succ_le_succ room⟩

namespace PinColumnGuard
variable (H : List (HubPlacement v g)) (old : List (Edge v))
    (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (r D : Nat)
    (deg : ∀ x,(rosterIncidence H x).length≤D) (y : Fin v)

def hostRows : List (Fin v) := y::oldNeighbors old y

def skeletonRows : List (Fin g) := (List.finRange g).filter (fun i=>decide (y∈skeleton i))

def nearRows : List (Fin g) :=
  (walkBall (rosterIncidence H) r (.inl y)).filterMap
    (fun a=>match a with | .inr i=>some i | .inl _=>none)

def uncommonRows : List (Fin g) :=
  (H.filter (fun h=>decide (h.site∈Z))).map HubPlacement.guest

def guestRows : List (Fin g) :=
  skeletonRows skeleton y++nearRows H r y++uncommonRows H Z

include deg in
theorem near_rows_size : (nearRows H r y).length≤(D+1)^r :=
  Nat.le_trans (List.length_filterMap_le ..) (walk_ball_length _ D deg _ _)

include deg in
theorem uncommon_rows_size (nd : (H.map hubKey).Nodup) :
    (uncommonRows H Z).length≤Z.length*D := by
  let hs (x : Fin v) := H.filter (fun h=>decide (h.site=x))
  have ndH : H.Nodup := List.Pairwise.of_map hubKey (fun _ _ ne eq=>ne (congrArg hubKey eq)) nd
  have p := List.Nodup.length_le_of_subset (ndH.filter (fun h=>decide (h.site∈Z))) (l₂:=Z.flatMap hs) (by
    intro h m
    exact List.mem_flatMap.mpr ⟨h.site,of_decide_eq_true (List.mem_filter.mp m).2,
      List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,decide_eq_true rfl⟩⟩)
  unfold uncommonRows
  rw [List.length_map]
  exact Nat.le_trans p (length_flat_cap Z hs D (fun x _ => by
    simpa only [rosterIncidence,List.length_map] using deg (.inl x)))

theorem near_rows_transpose (i : Fin g) (near : y∈ballHosts H r i) : i∈nearRows H r y := by
  have coord : (.inl y : Name v g)∈walkBall (rosterIncidence H) r (.inr i) := by
    obtain ⟨q,qm,e⟩ := List.mem_filterMap.mp near
    cases q with
    | inl z => exact (Option.some.inj e) ▸ qm
    | inr _ => cases e
  have a : Within (hubIncidence (rosterHome H)) r (.inr i) (.inl y) :=
    walk_ball_sound (rosterIncidence H) (fun {_ _} m=>rosterIncidence_exact H m) r coord
  have b := radius_reverse (hub_incidence_symm _) a
  exact List.mem_filterMap.mpr ⟨.inr i,within_walk_ball _ (fun q => roster_incidence_coverage H q) _ _ _ b,rfl⟩

theorem blocked_member {h : HubPlacement v g}
    (m : actualPinMask H old skeleton Z r h y=false) :
    h.site∈hostRows old y ∨ h.guest∈guestRows H skeleton Z r y := by
  have raw0 := of_decide_eq_false m
  have raw : y∈guardTargets H old skeleton Z r h := Classical.byContradiction raw0
  simp only [guardTargets,List.mem_cons,List.mem_append,or_assoc] at raw
  rcases raw with site|sk|old|near|zz
  · exact .inl (List.mem_cons.mpr (.inl site.symm))
  · exact .inr (List.mem_append_left _ (List.mem_append_left _
        (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true sk⟩)))
  · exact .inl (List.mem_cons.mpr (.inr (old_neighbors_flip _ old)))
  · have coord : (.inl y : Name v g)∈walkBall (rosterIncidence H) r (.inr h.guest) := by
      obtain ⟨q,qm,e⟩ := List.mem_filterMap.mp near
      cases q with
      | inl z => exact (Option.some.inj e) ▸ qm
      | inr _ => cases e
    have a : Within (hubIncidence (rosterHome H)) r (.inr h.guest) (.inl y) :=
      walk_ball_sound (rosterIncidence H) (fun {_ _} m=>rosterIncidence_exact H m) r coord
    have b := radius_reverse (hub_incidence_symm _) a
    exact .inr (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨.inr h.guest,within_walk_ball _ (fun q => roster_incidence_coverage H q) _ _ _ b,rfl⟩)))
  · by_cases a : exceptionalRosterGuest H Z h.guest=true
    · obtain ⟨p,ph,good⟩ := List.any_eq_true.mp a
      obtain ⟨u,t⟩ := of_decide_eq_true good
      exact .inr (List.mem_append_right _ (List.mem_map.mpr
        ⟨p,List.mem_filter.mpr ⟨ph,decide_eq_true t⟩,u⟩))
    · rw [ite_eq_right a] at zz
      cases zz

/- All omissions on a fixed physical column belong to literal
host/guest fibres. The estimate does not redundantly charge the
same pin bank in every row. -/
include deg in
theorem omitted_size (nd : (H.map hubKey).Nodup) :
    (H.filter (fun h=> !(actualPinMask H old skeleton Z r h y))).length≤
      D*(1+(oldNeighbors old y).length+(skeletonRows skeleton y).length+(D+1)^r+Z.length*D) := by
  let xs := hostRows old y
  let is := guestRows H skeleton Z r y
  let hs (x : Fin v) := H.filter (fun h=>decide (h.site=x))
  let gs (i : Fin g) := H.filter (fun h=>decide (h.guest=i))
  have ndH : H.Nodup := List.Pairwise.of_map hubKey (fun _ _ ne eq=>ne (congrArg hubKey eq)) nd
  have s := List.Nodup.length_le_of_subset (ndH.filter (fun h=> !(actualPinMask H old skeleton Z r h y)))
    (l₂:=xs.flatMap hs++is.flatMap gs) (by
      intro h m
      have b : actualPinMask H old skeleton Z r h y=false := by
        have z := (List.mem_filter.mp m).2
        cases k : actualPinMask H old skeleton Z r h y <;> simp_all
      rcases blocked_member H old skeleton Z r y b with hx|hi
      · exact List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨h.site,hx,List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,decide_eq_true rfl⟩⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨h.guest,hi,List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,decide_eq_true rfl⟩⟩))
  have f := length_flat_cap xs hs D (fun x _ => by
    simpa only [rosterIncidence,List.length_map] using deg (.inl x))
  have t := length_flat_cap is gs D (fun i _ => by
    simpa only [rosterIncidence,List.length_map] using deg (.inr i))
  have close := near_rows_size H r D deg y
  have rare := uncommon_rows_size H Z D deg nd
  rw [List.length_append] at s
  have u : xs.length+is.length≤1+(oldNeighbors old y).length+(skeletonRows skeleton y).length+(D+1)^r+Z.length*D := by
    simp only [xs,is,hostRows,guestRows,List.length_cons,List.length_append]
    omega
  apply Nat.le_trans s
  rw [Nat.mul_comm D _]
  exact Nat.le_trans (Nat.add_le_add f t) (by simpa only [Nat.add_mul] using Nat.mul_le_mul_right D u)

end PinColumnGuard
end BHPT.AtomPrep.PinMerge
