module
public import BHPT.AtomSkeletonChoice

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

structure SkeletonPlan (H : List (HubPlacement v g)) (schedule : List (Fin g)) where
  radius : Nat
  cap : Nat
  cap_pos : 0<cap
  fixedDegree : Nat
  perGuest : Nat
  saturated : Nat
  exceptionCount : Nat
  exceptional : Fin g→Bool
  pocket : List (Fin v)
  env : Rat
  env_nonneg : 0≤env
  weight : Fin g→Fin v→Rat
  density : ∀ i y,0≤weight i y ∧ weight i y≤env
  totalWeight : ∀ i,anchorSum (weight i)=(v:Rat)
  fixedRoom : ∀ x,(rosterIncidence H x).length≤fixedDegree
  guestRoom : ∀ i,schedule.countP (fun j => decide (i=j))≤perGuest
  exceptionalRoom : schedule.countP exceptional≤exceptionCount
  capacityRoom : schedule.length≤saturated*cap
  massRoom : (((2*perGuest+1)*(fixedDegree+max perGuest cap+1)^radius+
      (fixedDegree+max perGuest cap+1)^7+exceptionCount+pocket.length+saturated:Nat):Rat)*env≤(v:Rat)/2

def SkeletonPlan.mask {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    (P : SkeletonPlan H schedule) (A : List (HubPlacement v g)) (i : Fin g) (y : Fin v) : Bool :=
  skeletonAllowed H A P.radius P.cap P.exceptional P.pocket i y

def SkeletonPlan.mass {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    (P : SkeletonPlan H schedule) (A : List (HubPlacement v g)) (i : Fin g) (y : Fin v) : Rat :=
  anchorMeasure (P.weight i) (P.mask A i) y

theorem SkeletonPlan.actual_stage {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    (P : SkeletonPlan H schedule) (v0 : 0<v) (A : List (HubPlacement v g)) (todo : List (Fin g))
    (balance : (A.map HubPlacement.guest++todo).Perm schedule)
    (cap : ∀ y,(hostGuests A y).length≤P.cap) (i : Fin g) :
    anchorSum (P.mass A i)=1 ∧
      (∀ y,0≤P.mass A i y ∧ P.mass A i y≤2*P.env/(v:Rat)) ∧
      (∀ y,0<P.mass A i y→P.mask A i y=true) ∧
      (∃ y,0<P.mass A i y) := by
  let D := P.fixedDegree+max P.perGuest P.cap
  have each (i : Fin g) : (skelSites A i).length≤P.perGuest := by
    rw [skel_guest_size]
    have m := balance.countP_eq (fun j => decide (i=j))
    rw [List.countP_append] at m
    have t := P.guestRoom i
    omega
  have ex : (exceptionalSkeletonSites A P.exceptional).length≤P.exceptionCount := by
    rw [exceptional_skel_size]
    have m := balance.countP_eq P.exceptional
    rw [List.countP_append] at m
    have t := P.exceptionalRoom
    omega
  have s : (skeletonAtCapacity A P.cap).length≤P.saturated := by
    have t := balance.length_eq
    simp only [List.length_append,List.length_map] at t
    have paid := saturated_sites_paid A P.cap
    have x := P.capacityRoom
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans paid (by omega)) P.cap_pos
  have D0 : P.fixedDegree≤D := Nat.le_add_right _ _
  have b := skeleton_ban_count H A P.radius P.cap D P.perGuest P.exceptional P.pocket i
    (fun x => Nat.le_trans (P.fixedRoom x) D0)
    (current_skeleton_degree H A P.fixedDegree P.perGuest P.cap P.fixedRoom each cap) each
  have B :
      (skeletonBan H A P.radius P.cap P.exceptional P.pocket i).length≤
      (2*P.perGuest+1)*(D+1)^P.radius+(D+1)^7+P.exceptionCount+P.pocket.length+P.saturated := by omega
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr B) P.env_nonneg) P.massRoom
  exact skeleton_raw_weight H A P.radius P.cap P.exceptional P.pocket i (P.weight i) P.env v0
    P.env_nonneg (P.density i) (P.totalWeight i) h

/-- Each realized step carries its exact conditional probability and
the guard checked in the actual prefix. There is no global
unspecified placement function. -/
inductive SkeletonRun {H : List (HubPlacement v g)} {schedule : List (Fin g)} (P : SkeletonPlan H schedule) :
    List (Fin g)→List (HubPlacement v g)→List (HubPlacement v g)→Prop
  | nil (A) : SkeletonRun P [] A A
  | cons {i todo A B y} : 0<P.mass A i y→P.mask A i y=true→
      SkeletonRun P todo (addSkeleton A i y) B→SkeletonRun P (i::todo) A B

theorem SkeletonPlan.complete_from_prefix {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    (P : SkeletonPlan H schedule) (v0 : 0<v) :
    ∀ todo A,(A.map HubPlacement.guest++todo).Perm schedule→(∀ y,(hostGuests A y).length≤P.cap)→
      ∃ B,SkeletonRun P todo A B ∧ (B.map HubPlacement.guest).Perm schedule ∧
        ∀ y,(hostGuests B y).length≤P.cap := by
  intro todo
  induction todo with
  | nil =>
    intro A balance cap
    exact ⟨A,.nil A,by simpa only [List.append_nil] using balance,cap⟩
  | cons i todo ih =>
    intro A balance cap
    obtain ⟨_,_,support,y,prob⟩ := P.actual_stage v0 A (i::todo) balance cap i
    have pass := support y prob
    have n := (allowed_skeleton_rules pass).2.2.2.2.2.2
    have cap' := host_cap_preserved A i y P.cap cap n
    have eq : ((addSkeleton A i y).map HubPlacement.guest++todo).Perm schedule :=
      (List.perm_middle (a := i) (l₁ := A.map HubPlacement.guest) (l₂ := todo)).symm.trans balance
    obtain ⟨B,tr,orders,finalCap⟩ := ih (addSkeleton A i y) eq cap'
    exact ⟨B,.cons prob pass tr,orders,finalCap⟩

/-- Joint-pins nonhub skeleton, deterministic geometry part:
run the positive-weight choices up to the original schedule.
This includes the real saturation rule and physical co-occurrence
guard; weight tail tests are not part of this theorem. -/
theorem SkeletonPlan.complete {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    (P : SkeletonPlan H schedule) (v0 : 0<v) :
    ∃ B,SkeletonRun P schedule [] B ∧ (B.map HubPlacement.guest).Perm schedule ∧
      ∀ y,(hostGuests B y).length≤P.cap :=
  P.complete_from_prefix v0 schedule [] (List.Perm.refl _) (fun _ => Nat.zero_le _)

end BHPT.AtomPrep.PinMerge
