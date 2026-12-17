module
public import BHPT.SmallCoreSelectedNativeWeights

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted MultiLeaf DiffuseOwner
variable {m w : Nat} {F : Family m} {H : Graph w}
  (Q : Frames F H) (U : List (Fin w)) (len : U.length=m)

def rosterAt (x : Fin m) : Fin w := U.get (Fin.cast len.symm x)

theorem roster_at_injective (nd : U.Nodup) {x y : Fin m}
    (eq : rosterAt U len x=rosterAt U len y) : x=y :=
  Fin.ext ((List.Nodup.getElem_inj nd).mp eq)

theorem roster_at_surjects {x : Fin w} (hit : x∈U) :
    ∃ j : Fin m,rosterAt U len j=x := by
  obtain ⟨i,hi⟩ := List.get_of_mem hit
  exact ⟨Fin.cast len i,by simpa [rosterAt] using hi⟩

/-- Turn the actual stored image into the index Hall uses. This
does not choose or modify a single host address. -/
noncomputable def selected_of_images (sites : (i : Fin m)→List (Fin (F i).order))
    (nd : ∀ i,(sites i).Nodup) (live : ∀ i,sites i⊆(Q i).live)
    (selects : ∀ i u,u∈sites i→(Q i).placed.image u∈U) :
    SelectedSites Q (rosterAt U len) where
  sites := sites
  distinct := nd
  live := fun i _ h => live i h
  address := fun i u=>Classical.choose (roster_at_surjects U len (selects i u.val u.property))
  placed := fun i u=>(Classical.choose_spec (roster_at_surjects U len (selects i u.val u.property))).symm

theorem selected_of_images_weight (sites : (i : Fin m)→List (Fin (F i).order))
    (nd : ∀ i,(sites i).Nodup) (live : ∀ i,sites i⊆(Q i).live)
    (selects : ∀ i u,u∈sites i→(Q i).placed.image u∈U) (names : U.Nodup)
    (unspent : ∀ i u,u∈sites i→∀ t,t∈withheldLeaves (F i).graph u→t∉(Q i).live)
    (x i : Fin m) :
    (selected_of_images Q U len sites nd live selects).weight x i =
      mass (sites i) (fun u=>if (Q i).placed.image u=rosterAt U len x then tipCount (F i) u else 0) := by
  let S := selected_of_images Q U len sites nd live selects
  change S.weight x i=_
  rw [S.weight_full unspent]
  unfold SelectedSites.originalWeight
  have eq (u : {u // u∈sites i}) : S.address i u=x ↔
      (Q i).placed.image u.val=rosterAt U len x := by
    rw [S.placed i u]
    exact ⟨congrArg (rosterAt U len),roster_at_injective U len names⟩
  have same : ((sites i).attach.map (fun u => if S.address i u=x then tipCount (F i) u.val else 0))=
      (sites i).attach.map (fun u => if (Q i).placed.image u.val=rosterAt U len x then tipCount (F i) u.val else 0) := by
    apply List.map_congr_left
    intro u _
    by_cases h : S.address i u=x
    · exact (ite_eq_left h).trans (ite_eq_left ((eq u).mp h)).symm
    · exact (ite_eq_right h).trans (ite_eq_right (fun t=>h ((eq u).mpr t))).symm
  change ((sites i).attach.map (fun u => if S.address i u=x then tipCount (F i) u.val else 0)).sum=_
  rw [same]
  exact congrArg List.sum (List.attach_map_val (f:=fun u => if (Q i).placed.image u=rosterAt U len x then tipCount (F i) u else 0))

/-- Auxiliary leaves already paid into the passive set do not alter
the true occupancy test at a surviving selected label. -/
theorem frame_blocked_original (i y : Fin m) (core tips : List (Fin (F i).order))
    (image : Fin (F i).order→Fin w) (domain : (Q i).live=core++tips)
    (same : ∀ u∈core,(Q i).placed.image u=image u)
    (off : ∀ u∈tips,(Q i).placed.image u≠rosterAt U len y) :
    frameBlocked Q (rosterAt U len) y i=decide (rosterAt U len y∈core.map image) := by
  unfold frameBlocked
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨u,um,eq⟩ := List.mem_map.mp h
    rcases List.mem_append.mp (domain ▸ um) with old|spent
    · exact List.mem_map.mpr ⟨u,old,(same _ old).symm.trans eq⟩
    · exact (off u spent eq).elim
  · intro h
    obtain ⟨u,um,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨u,domain.symm ▸ List.mem_append_left _ um,(same _ um).trans e⟩

end BHPT.SmallCore.ExceptionalSelected
