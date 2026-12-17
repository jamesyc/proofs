module
public import BHPT.AtomSkeletonMasks

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

theorem skeleton_raw_weight (H A : List (HubPlacement v g)) (r cap : Nat) (exceptional : Fin g→Bool)
    (Z : List (Fin v)) (i : Fin g) (w : Fin v→Rat) (C : Rat)
    (v0 : 0<v) (C0 : 0≤C) (ww : ∀ y,0≤w y ∧ w y≤C) (norm : anchorSum w=(v:Rat))
    (fit : ((skeletonBan H A r cap exceptional Z i).length:Rat)*C≤(v:Rat)/2) :
    let mask := skeletonAllowed H A r cap exceptional Z i
    anchorSum (anchorMeasure w mask)=1 ∧
      (∀ y,0≤anchorMeasure w mask y ∧ anchorMeasure w mask y≤2*C/(v:Rat)) ∧
      (∀ y,0<anchorMeasure w mask y→mask y=true) ∧
      (∃ y,0<anchorMeasure w mask y) := by
  let mask := skeletonAllowed H A r cap exceptional Z i
  have rle := Rat.natCast_le_natCast.mpr (skeleton_reject_bound H A r cap exceptional Z i)
  have loss := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right rle C0) fit
  have half := anchor_denom_certified w mask C 0 ww
    (by rw [norm,Rat.sub_self,Rat.zero_mul]; exact ⟨by decide,Rat.le_refl⟩)
    (by simpa only [Rat.zero_mul,Rat.zero_add] using loss)
  have vpos : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have half0 : 0<(v:Rat)/2 :=
    Rat.mul_pos vpos (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have dpos : 0<anchorSum (anchorNum w mask) := by grind
  have one := anchor_measure_norm w mask dpos
  refine ⟨one,anchor_measure_bounds w mask v0 C C0 ww half,?_,?_⟩
  · intro y p
    cases z : mask y
    · have t : anchorMeasure w mask y=0 := by simp [anchorMeasure,anchorNum,z]
      exact False.elim ((Rat.ne_of_gt p) t)
    · exact z
  · by_cases ex : ∃ y,0<anchorMeasure w mask y
    · exact ex
    · have e (y : Fin v) (_ : y∈List.finRange v) : anchorMeasure w mask y≤0 :=
        Rat.not_lt.mp (fun p => ex ⟨y,p⟩)
      have s := rat_sum_map_le (List.finRange v) (anchorMeasure w mask) (fun _ => 0) e
      rw [rat_sum_const,Rat.mul_zero] at s
      change anchorSum (anchorMeasure w mask)≤0 at s
      rw [one] at s
      exact False.elim ((by decide : ¬ (1:Rat)≤0) s)

theorem skel_guest_size (A : List (HubPlacement v g)) (i : Fin g) :
    (skelSites A i).length=(A.map HubPlacement.guest).countP (fun j => decide (i=j)) := by
  rw [List.countP_map,List.countP_eq_length_filter]
  simp only [skelSites,List.length_map,Function.comp_def]
  congr 1
  apply List.filter_congr
  intro a _
  exact Bool.eq_iff_iff.mpr (by simp [eq_comm])

theorem exceptional_skel_size (A : List (HubPlacement v g)) (E : Fin g→Bool) :
    (exceptionalSkeletonSites A E).length=(A.map HubPlacement.guest).countP E := by
  rw [List.countP_map,List.countP_eq_length_filter]
  simp only [exceptionalSkeletonSites,List.length_map,Function.comp_def]

theorem current_skeleton_degree (H A : List (HubPlacement v g)) (D F cap : Nat)
    (hub : ∀ x,(rosterIncidence H x).length≤D)
    (guest : ∀ i,(skelSites A i).length≤F) (host : ∀ x,(hostGuests A x).length≤cap) :
    ∀ x,(rosterIncidence (H++A) x).length≤D+max F cap := by
  intro x
  have h := hub x
  cases x with
  | inl y =>
    have a := host y
    rw [host_guests_card] at a
    have b := Nat.le_trans a (Nat.le_max_right F cap)
    simp only [rosterIncidence,List.filter_append,List.length_map,List.length_append] at *
    omega
  | inr i =>
    have a := guest i
    rw [guest_sites_card] at a
    have b := Nat.le_trans a (Nat.le_max_left F cap)
    simp only [rosterIncidence,List.filter_append,List.length_map,List.length_append] at *
    omega

end BHPT.AtomPrep.PinMerge
