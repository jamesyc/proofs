module
public import BHPT.AtomSkeletonGeometry

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

def exceptionalSkeletonSites (A : List (HubPlacement v g)) (exceptional : Fin g→Bool) : List (Fin v) :=
  (A.filter (fun h => exceptional h.guest)).map HubPlacement.site

def skeletonBan (H A : List (HubPlacement v g)) (r cap : Nat) (exceptional : Fin g→Bool)
    (Z : List (Fin v)) (i : Fin g) : List (Fin v) :=
  nearHosts H r (.inr i) ++
  (skelSites A i).flatMap (fun x => nearHosts H r (.inl x)) ++
  (nearGuests H r (.inr i)).flatMap (skelSites A) ++
  nearHosts (H++A) 7 (.inr i) ++
  (if exceptional i then exceptionalSkeletonSites A exceptional else []) ++
  (if (skelSites A i).any (fun x => decide (x∈Z)) then Z else []) ++
  skeletonAtCapacity A cap

def skeletonAllowed (H A : List (HubPlacement v g)) (r cap : Nat) (exceptional : Fin g→Bool)
    (Z : List (Fin v)) (i : Fin g) (y : Fin v) : Bool :=
  decide (y∉skeletonBan H A r cap exceptional Z i)

theorem skeleton_ban_count (H A : List (HubPlacement v g)) (r cap D F : Nat)
    (exceptional : Fin g→Bool) (Z : List (Fin v)) (i : Fin g)
    (old : ∀ x,(rosterIncidence H x).length≤D)
    (live : ∀ x,(rosterIncidence (H++A) x).length≤D)
    (per : ∀ j,(skelSites A j).length≤F) :
    (skeletonBan H A r cap exceptional Z i).length≤
      (2*F+1)*(D+1)^r+(D+1)^7+(exceptionalSkeletonSites A exceptional).length+Z.length+(skeletonAtCapacity A cap).length := by
  let q := (D+1)^r
  have a := near_hosts_cap H r D (.inr i) old
  have b := Nat.le_trans (flatMap_length_bound (skelSites A i) (fun x => nearHosts H r (.inl x)) q
    (fun x _ => near_hosts_cap H r D (.inl x) old)) (Nat.mul_le_mul_right q (per i))
  have c := Nat.le_trans (flatMap_length_bound (nearGuests H r (.inr i)) (skelSites A) F
    (fun j _ => per j)) (Nat.mul_le_mul_right F (near_guests_cap H r D (.inr i) old))
  have d := near_hosts_cap (H++A) 7 D (.inr i) live
  have e : (if exceptional i then exceptionalSkeletonSites A exceptional else []).length
      ≤(exceptionalSkeletonSites A exceptional).length := by split <;> simp
  have z : (if (skelSites A i).any (fun x => decide (x∈Z)) then Z else []).length≤Z.length := by split <;> simp
  unfold skeletonBan
  simp only [List.length_append]
  change (nearHosts H r (.inr i)).length≤q at a
  change _≤(2*F+1)*q+(D+1)^7+(exceptionalSkeletonSites A exceptional).length+Z.length+(skeletonAtCapacity A cap).length
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,show 2*(F*q)=F*q+F*q by omega]
  rw [Nat.mul_comm q F] at c
  omega

theorem skeleton_reject_bound (H A : List (HubPlacement v g)) (r cap : Nat) (exceptional : Fin g→Bool)
    (Z : List (Fin v)) (i : Fin g) :
    anchorReject (skeletonAllowed H A r cap exceptional Z i)≤(skeletonBan H A r cap exceptional Z i).length := by
  unfold anchorReject
  have incl : (List.finRange v).filter (fun y => !(skeletonAllowed H A r cap exceptional Z i y)) ⊆
      skeletonBan H A r cap exceptional Z i := by
    intro y m
    have e := (List.mem_filter.mp m).2
    simpa only [skeletonAllowed,Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] using e
  exact List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) incl

theorem allowed_skeleton_rules {H A : List (HubPlacement v g)} {r cap : Nat} {exceptional : Fin g→Bool}
    {Z : List (Fin v)} {i : Fin g} {y : Fin v} (pass : skeletonAllowed H A r cap exceptional Z i y=true) :
    (¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl y)) ∧
    (∀ x∈skelSites A i,¬Within (hubIncidence (rosterHome H)) r (.inl x) (.inl y)) ∧
    (∀ j∈hostGuests A y,¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inr j)) ∧
    (¬Within (hubIncidence (rosterHome (H++A))) 7 (.inr i) (.inl y)) ∧
    (exceptional i=true→∀ j∈hostGuests A y,exceptional j=false) ∧
    (y∈Z→∀ x∈skelSites A i,x∉Z) ∧
    (y∉skeletonAtCapacity A cap) := by
  have a := of_decide_eq_true pass
  have bans :
      ¬ (y∈nearHosts H r (.inr i) ∨
          y∈(skelSites A i).flatMap (fun x => nearHosts H r (.inl x)) ∨
          y∈(nearGuests H r (.inr i)).flatMap (skelSites A) ∨
          y∈nearHosts (H++A) 7 (.inr i) ∨
          y∈(if exceptional i then exceptionalSkeletonSites A exceptional else []) ∨
          y∈(if (skelSites A i).any (fun x => decide (x∈Z)) then Z else []) ∨
          y∈skeletonAtCapacity A cap) := by
    simpa only [skeletonBan,List.mem_append,or_assoc] using a
  refine ⟨fun e => bans (.inl (near_hosts_mem H r _ y e)),?_,?_,
    fun e => bans (.inr (.inr (.inr (.inl (near_hosts_mem (H++A) 7 _ y e))))),?_,?_,
    fun e => bans (.inr (.inr (.inr (.inr (.inr (.inr e))))))⟩
  · intro x m e
    exact bans (.inr (.inl (List.mem_flatMap.mpr ⟨x,m,near_hosts_mem H r _ y e⟩)))
  · intro j m e
    have Y := (on_guest_sites A j y).mpr ((on_host_guests A j y).mp m)
    exact bans (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨j,near_guests_mem H r _ j e,Y⟩))))
  · intro b j m
    cases ex : exceptional j
    · rfl
    · apply False.elim
      obtain ⟨h,hm,hG,hY⟩ := (on_host_guests A j y).mp m
      have z : y∈exceptionalSkeletonSites A exceptional := List.mem_map.mpr
        ⟨h,List.mem_filter.mpr ⟨hm,by rwa [hG]⟩,hY⟩
      exact bans (.inr (.inr (.inr (.inr (.inl (by simpa only [b,ite_true] using z))))))
  · intro m x hx hZ
    have z : (skelSites A i).any (fun x => decide (x∈Z))=true :=
      List.any_eq_true.mpr ⟨x,hx,decide_eq_true hZ⟩
    exact bans (.inr (.inr (.inr (.inr (.inr (.inl (by simpa only [z,ite_true] using m)))))))

/-- A previous co-skeleton pair or an already used edge at an old
host gives an explicit length-three route from the new guest. This
is the actual physical freshness argument, not an independent edge mask. -/
theorem allowed_no_physical_collision {H A : List (HubPlacement v g)} {r cap : Nat}
    {exceptional : Fin g→Bool} {Z : List (Fin v)} {i : Fin g} {x y : Fin v}
    (pass : skeletonAllowed H A r cap exceptional Z i y=true)
    (ix : rosterHome (H++A) i x) :
    ¬rosterHome (H++A) i y ∧
      ∀ j,rosterHome (H++A) j x→¬rosterHome (H++A) j y := by
  have no := (allowed_skeleton_rules pass).2.2.2.1
  refine ⟨?_,?_⟩
  · intro e
    exact no ⟨[.inl y],⟨e,rfl⟩,by simp⟩
  · exact fun j jx jy => no (cooccurrence_implies_short_trace (H++A) i j x y ix jx jy)

end BHPT.AtomPrep.PinMerge
