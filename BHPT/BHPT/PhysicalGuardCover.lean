module
public import BHPT.PhysicalPrimaryFloor
public import BHPT.PhysicalWideRelease

@[expose] public section

/-! Every reason for a target to be vetoed on a nonempty history
is charged either to a short guest list, one predecessor, or a
two-hop walk. No conditional independence of those lists is used. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (Z : NativeAnchorState D v O E) (z : Fin v)

def usedGuests := (List.finRange g).filter fun i=>decide (z∈Z.cur.S.newSlots i)

theorem used_site (good : D.Sound) (done : Z.cur.done) (i : Fin g)
    (bad : z∈Z.cur.S.newSlots i) : 1≤Z.cur.sourceRow i z := by
  let L := (D i).newOrder
  have mem (x) (m : x∈L) : x∈(D i).placedIDs (Z.cur.A i).1 := by
    rw [Z.cur.full_placed done]
    exact List.mem_append_right _ m
  have nd : (L.map (Z.cur.label i)).Nodup := by
    apply List.pairwise_map.mpr
    exact (good i).newOrder_nodup.imp_of_mem (fun {x y} hx hy n h=>n
      ((Z.cur.A i).2.injection x (mem x hx) y (mem y hy) h))
  have sub : L.map (Z.cur.label i)⊆Z.cur.S.newSlots i := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact Z.cur.newCover i x (by rw [done i,List.take_length];exact hx)
  have claim : z∈L.map (Z.cur.label i) := by
    by_cases yes : z∈L.map (Z.cur.label i)
    · exact yes
    have cut := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨yes,nd⟩)
      (List.cons_subset.mpr ⟨bad,sub⟩)
    rw [List.length_cons,List.length_map,Z.cur.slotCount,done i] at cut
    exact False.elim (Nat.not_succ_le_self _ cut)
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp claim
  apply Nat.le_trans _ (Tariff.point (mem x hx) (fun y=>if z=Z.cur.label i y then anchorCharge D i y else 0))
  rw [ite_eq_left eq.symm,anchorCharge,ite_eq_left hx]
  omega

theorem used_guests_cost (good : D.Sound) (done : Z.cur.done)
    (stock : Z.cur.exactCharges) : (usedGuests Z z).length≤labelMultiplicity Z.cur.S.charges z := by
  rw [stock,sourceColumn,Orientation.series_map]
  have b : ((usedGuests Z z).map (fun _=>1)).sum=(usedGuests Z z).length := by
    rw [DegreeLedger.sum_map_const,Nat.one_mul]
  rw [←b,usedGuests,Tariff.filter]
  apply DegreeLedger.sum_map_le
  intro i _
  split
  · next h => exact used_site Z z good done i (of_decide_eq_true h)
  exact Nat.zero_le _

def nearList := nearHosts Z.cur.S.fixedHubs Z.cur.S.radius (.inl z)

def watched := nearList Z z ++ saturatedLabels (oldNeighbors Z.cur.S.allLinks z) Z.cur.S.pairCap ++
  oldNeighbors Z.cur.S.liveDirect z

def faultGuests (X : U.Scaffold v) := usedGuests Z z ++
  nearGuests Z.cur.S.fixedHubs Z.cur.S.radius (.inl z) ++ (nearList Z z).flatMap X.occupiedBy

theorem near_reversed {H : List (HubPlacement v g)} {r : Nat} {t : Fin v}
    (near : z∈nearHosts H r (.inl t)) : t∈nearHosts H r (.inl z) := by
  obtain ⟨q,qm,e⟩ := List.mem_filterMap.mp near
  cases q with
  | inl a =>
    have h := Option.some.inj e
    subst a
    exact near_hosts_mem _ _ _ _ (radius_reverse (hub_incidence_symm _)
      (walk_ball_sound (rosterIncidence H) (fun {_ _} m=>rosterIncidence_exact H m) _ qm))
  | inr _ => cases e

theorem neighbors_reversed (E : List (Edge v)) {t : Fin v}
    (m : z∈oldNeighbors E t) : t∈oldNeighbors E z := by
  have h : 0<labelMultiplicity (oldNeighbors E t) z :=
    List.countP_pos_iff.mpr ⟨z,m,decide_eq_true rfl⟩
  rw [label_mult_neighbors_symm] at h
  obtain ⟨a,ha,eq⟩ := List.countP_pos_iff.mp h
  rwa [←of_decide_eq_true eq]

theorem watch_shape {H : List (HubPlacement v g)} {r pair cap b D₀ : Nat}
    (good : D.Sound) (post : Z.ShortReady H r pair cap b)
    (pins : ∀ i,(rosterIncidence H i).length≤D₀) (pair0 : 0<pair) :
    (watched Z z).length≤(D₀+1)^r+(cap+b)+(cap+b) := by
  have a := post.1.raw_degrees good z
  rw [post.2.2.2.2.2.2] at a
  have sat := saturated_labels_bound _ pair (cap+b) pair0
    (Nat.le_trans a.1 (Nat.le_mul_of_pos_right _ pair0))
  rw [watched,List.length_append,List.length_append,nearList,
    post.2.2.2.1,post.2.2.2.2.1,post.2.2.2.2.2.1]
  exact Nat.add_le_add (Nat.add_le_add (near_hosts_cap _ _ _ _ pins) sat) a.2

theorem faults_short {H : List (HubPlacement v g)} {r pair cap b D₀ : Nat}
    (good : D.Sound) (post : Z.ShortReady H r pair cap b)
    (pins : ∀ i,(rosterIncidence H i).length≤D₀) (done : Z.cur.done) (X : U.Scaffold v) :
    (faultGuests Z z X).length≤cap+b+(D₀+1)^r+(D₀+1)^r*X.columnCap := by
  have a := Nat.le_trans (used_guests_cost Z z good done post.1.stocks) (post.1.actual z)
  rw [post.2.2.2.2.2.2] at a
  rw [faultGuests,List.length_append,List.length_append,nearList,post.2.2.2.1,post.2.2.2.2.1]
  exact Nat.add_le_add (Nat.add_le_add a (near_guests_cap _ _ _ _ pins))
    (Nat.le_trans (flatMap_length_bound _ _ _ (fun x _=>X.occupied_at x))
      (Nat.mul_le_mul_right _ (near_hosts_cap _ _ _ _ pins)))

theorem guard_cover (X : U.Scaffold v)
    (retain : ∀ i,∀ x∈(D i).skeleton,Z.cur.label i x∈X.occupied i)
    (strict : labelMultiplicity Z.cur.S.charges z<Z.cur.S.hostCap)
    (i : Fin g) (x : Fin (F i).order) (bad : z∈guards Z i x) :
    i∈faultGuests Z z X ∨
    (∃ y∈(D i).follow [.both] x,Z.cur.label i y∈watched Z z) ∨
    (∃ y∈(D i).follow [.both,.direct] x,Z.cur.label i y∈nearList Z z) := by
  simp only [guards,AnchorGuardStock.targets,List.mem_append] at bad
  rw [AnchorTopology.follow_one,AnchorTopology.follow_two]
  rcases bad with (((((slot|own)|close)|sat)|live)|maxed)
  · exact .inl (List.mem_append_left _ (List.mem_append_left _
      (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true slot⟩)))
  · obtain ⟨t,m,e⟩ := List.mem_filterMap.mp (PinColumnGuard.near_rows_transpose _ _ _ _ own)
    left;apply List.mem_append_left;apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨t,m,by cases t <;> exact e⟩
  · obtain ⟨t,m,tz⟩ := List.mem_flatMap.mp close
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    have rev := near_reversed z tz
    rw [closer,List.mem_append,List.mem_append] at h
    rcases h with ((s|p)|q)
    · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,rev,
        List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true
          (retain i y (List.mem_filter.mp s).1)⟩⟩))
    · exact .inr (.inl ⟨y,p,List.mem_append_left _ (List.mem_append_left _ rev)⟩)
    exact .inr (.inr ⟨y,q,rev⟩)
  · obtain ⟨t,m,tz⟩ := List.mem_flatMap.mp sat
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    have u := of_decide_eq_true (List.mem_filter.mp tz).2
    rw [label_mult_neighbors_symm] at u
    exact .inr (.inl ⟨y,h,List.mem_append_left _ (List.mem_append_right _
      (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true u⟩))⟩)
  · obtain ⟨t,m,tz⟩ := List.mem_flatMap.mp live
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    exact .inr (.inl ⟨y,List.mem_append_left _ h,List.mem_append_right _ (neighbors_reversed z _ tz)⟩)
  exact False.elim ((Nat.not_le.mpr strict) (of_decide_eq_true (List.mem_filter.mp maxed).2))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
