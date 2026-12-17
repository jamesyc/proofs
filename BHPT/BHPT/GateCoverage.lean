module
public import BHPT.OldGateBias
public import BHPT.AtomAnchorSourceFar

@[expose] public section
/-! Every touched three-wire skeleton term exposes either the guest or
its *actual* preassigned nonhub image. Each fibre is bounded from the
same skeleton chronology: no assumption that labels are injective
over all guests, and no extra randomness. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)

private theorem cap_end {H : List (HubPlacement v g)} {W : List (Fin g)}
    {P : SkeletonPlan H W} {todo : List (Fin g)} {A B : List (HubPlacement v g)}
    (run : SkeletonRun P todo A B)
    (before : ∀ p,(hostGuests A p).length≤P.cap) :
    ∀ p,(hostGuests B p).length≤P.cap := by
  induction run with
  | nil => exact before
  | @cons i _ A _ y _ pass _ ih =>
    exact ih (host_cap_preserved A i y P.cap before
      (allowed_skeleton_rules pass).2.2.2.2.2.2)

theorem skel_host_cap (p : Fin v) : (hostGuests X.skel p).length≤X.bound.cap :=
  cap_end X.skelRun (fun _=>Nat.zero_le _) p

theorem skel_guest_cap (i : Fin g) : (skelSites X.skel i).length≤X.bound.perGuest := by
  have h := X.bound.guestRoom i
  conv at h => lhs; rw [X.skel_names,List.map_reverse,List.countP_reverse]
  rwa [skel_guest_size]

def ticket (i : Fin U.nonhubSites.length) := U.nonhubSites.get i
def skelPair (i : Fin U.nonhubSites.length) : Fin g × Fin v :=
  ((ticket i).1,X.label (ticket i).1 (ticket i).2)

theorem ticket_in (i : Fin U.nonhubSites.length) :
    (ticket i).2∈(U (ticket i).1).nonhubIDs :=
  U.nonhub_sites_mem.mp (List.get_mem _ i)

theorem skelpair_on (i : Fin U.nonhubSites.length) :
    rosterHome X.skel (X.skelPair i).1 (X.skelPair i).2 := X.home_nonhub (ticket_in i)

theorem skelpair_far (i : Fin U.nonhubSites.length) :
    ¬Within (hubIncidence (rosterHome X.hub)) X.bound.radius
      (.inr (X.skelPair i).1) (.inl (X.skelPair i).2) :=
  X.skelRun.nonhub_guest_far (by intro _ _ e; simp [rosterHome] at e) _ _ (X.skelpair_on i)

theorem skelpair_inj {i j : Fin U.nonhubSites.length} (eq : X.skelPair i=X.skelPair j) : i=j := by
  have nd : U.nonhubSites.Nodup := U.gather_sites_nd _ (fun k => ((X.valid k).skeleton_nodup _).filter _)
  have inj (a b : FamilyAnchorSite F) (p : a.2∈(U a.1).nonhubIDs)
      (q : b.2∈(U b.1).nonhubIDs)
      (eq : (a.1,X.label a.1 a.2)=(b.1,X.label b.1 b.2)) : a=b := by
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    obtain ⟨e,h⟩ := Prod.mk.inj eq
    change a=b at e
    subst b
    exact congrArg (Sigma.mk a) (X.label_inj a (List.mem_filter.mp p).1 (List.mem_filter.mp q).1 h)
  exact Fin.ext (nd.getElem_inj (hi:=i.isLt) (hj:=j.isLt) |>.mp (inj _ _ (ticket_in i) (ticket_in j) eq))

def gateWidth : Nat := X.bound.perGuest + X.bound.cap + 3

theorem gate_coverage (L : List (Fin U.nonhubSites.length)) (nd : L.Nodup) (Y : List (Name v g))
    (seen : ∀ i∈L,Sum.inr (X.skelPair i).1∈Y ∨ Sum.inl (X.skelPair i).2∈Y) :
    L.length≤X.gateWidth*Y.length := by
  let parts : Name v g→List (Fin g×Fin v)
    | .inr i => (skelSites X.skel i).map (i,·)
    | .inl p => (hostGuests X.skel p).map (·,p)
  have hit (i) (m : i∈L) : X.skelPair i∈Y.flatMap parts := by
    rcases seen i m with h|h
    · exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr
        ⟨_,(on_guest_sites ..).mpr (X.skelpair_on i),rfl⟩⟩
    · exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr
        ⟨_,(on_host_guests ..).mpr (X.skelpair_on i),rfl⟩⟩
  have q := injective_image_le L _ X.skelPair nd (fun _ _ e=>X.skelpair_inj e) hit
  rw [Nat.mul_comm]
  apply Nat.le_trans q (flatMap_length_bound Y parts X.gateWidth ?_)
  intro x _
  unfold gateWidth
  cases x with
  | inl p => simp only [parts,List.length_map]; have h := X.skel_host_cap p;omega
  | inr i => simp only [parts,List.length_map]; have h := X.skel_guest_cap i;omega

theorem gate_count : U.nonhubSites.length≤X.gateWidth*g := by
  have h := X.gate_coverage _ (List.nodup_finRange _)
    ((List.finRange g).map Sum.inr) (fun i _=>.inl (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩))
  simpa only [List.length_finRange,List.length_map] using h

end BHPT.AtomPrep.AtomDecomposition.Scaffold
