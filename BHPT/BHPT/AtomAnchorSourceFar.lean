module
public import BHPT.AtomAnchorChargedStart

@[expose] public section

/-! Name separation for the same original prefixes and paid
old allocations, including the two-predecessor meeting case. -/
namespace BHPT.AtomPrep
open PinMerge
variable {g v K : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

namespace PinMerge
theorem SkeletonRun.nonhub_guest_far {H : List (HubPlacement v g)} {W : List (Fin g)}
    {P : SkeletonPlan H W} {todo A B} (run : SkeletonRun P todo A B)
    (before : ∀ i x,rosterHome A i x→¬Within (hubIncidence (rosterHome H)) P.radius (.inr i) (.inl x)) :
    ∀ i x,rosterHome B i x→¬Within (hubIncidence (rosterHome H)) P.radius (.inr i) (.inl x) := by
  induction run with
  | nil => exact before
  | @cons i todo A B y prob pass run ih =>
    apply ih
    intro j x m
    have c := roster_home_prepend [] A i j y x
    simp only [List.nil_append] at c
    rcases c.mp m with earlier|⟨rfl,rfl⟩
    · exact before _ _ earlier
    · exact (allowed_skeleton_rules pass).1
end PinMerge

namespace FamilyAnchorState

def GuestFar (A : FamilyAnchorState D v O E) : Prop :=
  ∀ i,∀ a∈(D i).placedIDs (A.A i).1,a∉(D i).hubs→
    ¬Within (hubIncidence (rosterHome A.S.fixedHubs)) A.S.radius (.inr i) (.inl (A.label i a))

def FixedFar (A : FamilyAnchorState D v O E) : Prop :=
  ∀ i,∀ a∈(D i).nonhubIDs,∀ b∈(D i).nonhubIDs,a≠b→
    ¬Within (hubIncidence (rosterHome A.S.fixedHubs)) A.S.radius (.inl (A.label i a)) (.inl (A.label i b))

theorem guest_far_advance (A : FamilyAnchorState D v O E) (good : D.Sound) (far : A.GuestFar)
    (i : Fin g) {tag : AnchorTags v g} {hk : (A.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (A.A i).2 A.S i tag hk (O i) E charge) :
    (A.advance good i R).GuestFar := by
  intro j a m h
  change ¬Within (hubIncidence (rosterHome A.S.fixedHubs)) A.S.radius
    (.inr j) (.inl ((A.advance good i R).label j a))
  have depth := congrFun (A.slot_depth_step good i R) j
  by_cases e : j=i
  · subst j
    have d : ((A.advance good i R).A i).1=(A.A i).1+1 := by
      simpa only [SmallCore.bump,ite_true] using depth
    rw [d,(D i).placed_succ _ hk,List.mem_append,List.mem_singleton] at m
    rcases m with old|rfl
    · have lab := A.previous_label good i i R old
      change (A.advance good i R).label i a=A.label i a at lab
      rw [lab]
      exact far i a old h
    · have lab := A.next_label good i R
      change (A.advance good i R).label i ((D i).current (A.A i).1 hk)=R.site at lab
      rw [lab]
      exact (AnchorGuardStock.rules R.allowed).2.1
  · have d : ((A.advance good i R).A j).1=(A.A j).1 := by
      simpa only [SmallCore.bump,ite_eq_right (Ne.symm e),Nat.add_zero] using depth
    rw [d] at m
    have lab := A.previous_label good i j R m
    change (A.advance good i R).label j a=A.label j a at lab
    rw [lab]
    exact far j a m h

theorem fixed_far_advance (A : FamilyAnchorState D v O E) (good : D.Sound) (far : A.FixedFar)
    (i : Fin g) {tag : AnchorTags v g} {hk : (A.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (A.A i).2 A.S i tag hk (O i) E charge) :
    (A.advance good i R).FixedFar := by
  intro j x hx y hy ne
  change ¬Within (hubIncidence (rosterHome A.S.fixedHubs)) A.S.radius
    (.inl ((A.advance good i R).label j x)) (.inl ((A.advance good i R).label j y))
  have fx := A.previous_label good i j R ((D j).nonhub_inside_placed x hx (A.A j).1)
  have fy := A.previous_label good i j R ((D j).nonhub_inside_placed y hy (A.A j).1)
  change (A.advance good i R).label j x=A.label j x at fx
  change (A.advance good i R).label j y=A.label j y at fy
  rw [fx,fy]
  exact far j x hx y hy ne

theorem earlier_far_guest (A : FamilyAnchorState D v O E) (good : D.Sound) (f : A.GuestFar)
    (i : Fin g) (hk : (A.A i).1<(D i).newOrder.length) {y}
    (m : y∈(A.A i).2.earlierLabels hk) :
    ¬Within (hubIncidence (rosterHome A.S.fixedHubs)) A.S.radius (.inr i) (.inl y) := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  exact f i a ((D i).all_earlier_placed (good i) _ hk h) ((good i).previous_nonhub h)

theorem earlier_far_pair (A : FamilyAnchorState D v O E) (good : D.Sound) (f : A.FixedFar)
    (i : Fin g) (meeting : (D i).MeetingOlder)
    (hk : (A.A i).1<(D i).newOrder.length) {x y}
    (h : x∈(A.A i).2.earlierLabels hk) (m : y∈(A.A i).2.earlierLabels hk) (ne : x≠y) :
    ¬Within (hubIncidence (rosterHome A.S.fixedHubs)) A.S.radius (.inl x) (.inl y) :=
  (A.A i).2.earlier_label_geometry (good i) meeting hk A.S.fixedHubs A.S.radius (f i) (A.away i) x h y m ne

end FamilyAnchorState

namespace AtomDecomposition.Scaffold

variable (A : D.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (P : ActualHubAllocation A.hub (A.actualPinPool Z r))

theorem initial_guest_far (pair cap : Nat) (radiusOK : A.bound.radius=r) :
    (A.chargedAnchors P r pair cap).cur.GuestFar := by
  intro i a h nh
  change a∈(D i).placedIDs 0 at h
  have old : a∈(D i).old := by simpa [AnchorTopology.placedIDs] using h
  change ¬Within (hubIncidence (rosterHome A.hub)) r (.inr i) (.inl (A.oldLabel P i a))
  by_cases e : a∈(D i).skeleton
  · have m : a∈(D i).nonhubIDs := List.mem_filter.mpr ⟨e,decide_eq_true nh⟩
    rw [A.label_keeps_scaffold P e,←radiusOK]
    exact A.skelRun.nonhub_guest_far (by intro _ _ empty; simp [rosterHome] at empty) i _ (A.home_nonhub m)
  · obtain ⟨p,m⟩ := A.old_is_pin old e
    rw [A.label_pin P m]
    have x := (P.guard_safe A.skeletonEdges A.occupied Z r _ (A.pinIndex m)).2.2
    rw [A.hostHub_guest (A.hubOf m)] at x
    exact x

theorem initial_fixed_far (pair cap : Nat) (radiusOK : A.bound.radius=r) :
    (A.chargedAnchors P r pair cap).cur.FixedFar := by
  intro i x hx y hy ne
  change ¬Within (hubIncidence (rosterHome A.hub)) r (.inl (A.oldLabel P i x)) (.inl (A.oldLabel P i y))
  rw [A.label_keeps_scaffold P (List.mem_filter.mp hx).1,
    A.label_keeps_scaffold P (List.mem_filter.mp hy).1,←radiusOK]
  exact A.nonhub_far hx hy ne

end AtomDecomposition.Scaffold
end BHPT.AtomPrep
