module
public import BHPT.AtomAnchorPointwise
public import BHPT.AtomSkeletonPartner
public import BHPT.AtomHubAdmittedRun

@[expose] public section

/-! Start the common anchor run from the true old-source bank. Old
skeleton edges are bought from literal source edges: if either
endpoint is a nonhub, short-cycle exclusion protects the physical
pair; if both are hubs the original greedy hub admission protects it. -/
namespace BHPT.AtomPrep

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}

namespace FamilyAnchorState

def start (D : AtomDecomposition F K) (H : List (HubPlacement v g)) (r pair cap : Nat)
    (oldCharge : List (Fin v)) (slot : Fin g→List (Fin v)) (edges : List (Edge v))
    (L : (i : Fin g)→Fin (F i).order→Fin v)
    (inj : ∀ i,∀ x∈(D i).old,∀ y∈(D i).old,L i x=L i y→x=y)
    (cover : ∀ i,∀ x∈(D i).old,L i x∈slot i)
    (cleanS : ∀ i,(slot i).Nodup) (cleanE : edges.Nodup) :
    FamilyAnchorState D v slot edges where
  A i := ⟨0,⟨L i,by simpa [AnchorTopology.placedIDs] using inj i⟩⟩
  S := ⟨H,r,fun _ => [],[],[],oldCharge,pair,cap⟩
  bounded := fun _ => Nat.zero_le _
  oldCover := cover
  newCover i := by simp
  slots i := by simpa using cleanS i
  slotCount _ := rfl
  edges := by simpa using cleanE
  pair _ _ := Nat.zero_le _
  away i := AnchorPrefix.new_away_initial _ _ _

def start_paid (D : AtomDecomposition F K) (H : List (HubPlacement v g)) (r pair cap : Nat)
    (oldCharge : List (Fin v)) (slot : Fin g→List (Fin v)) (edges : List (Edge v))
    (L : (i : Fin g)→Fin (F i).order→Fin v)
    (inj : ∀ i,∀ x∈(D i).old,∀ y∈(D i).old,L i x=L i y→x=y)
    (cover : ∀ i,∀ x∈(D i).old,L i x∈slot i)
    (cleanS : ∀ i,(slot i).Nodup) (cleanE : edges.Nodup)
    (book : List (Leaf.Occurrence F×Edge v)) (physical : book.map Prod.snd=edges)
    (complete : ∀ o, o∈Leaf.occurrences F→o.2.low∈(D o.1).old→o.2.high∈(D o.1).old→
      ∃ e,(o,e)∈book ∧ e.val=AtomDecomposition.name L o) :
    NativeAnchorState D v slot edges := by
  let P := start D H r pair cap oldCharge slot edges L inj cover cleanS cleanE
  refine ⟨P,⟨[],rfl,?_⟩,⟨book,by change book.map Prod.snd=edges++[]; rwa [List.append_nil],?_⟩⟩
  · intro b h
    have m := h.1
    change b.2.1∈(D b.1).newOrder.take 0 at m
    simp at m
  · intro o h
    have m := h.2
    change o.2.low∈(D o.1).placedIDs 0 ∧ o.2.high∈(D o.1).placedIDs 0 at m
    have e := complete o h.1 (by simpa [AnchorTopology.placedIDs] using m.1)
      (by simpa [AnchorTopology.placedIDs] using m.2)
    exact e

end FamilyAnchorState

namespace PinMerge

theorem roster_home_iff_sites (H : List (HubPlacement v g)) (i : Fin g) (x : Fin v) :
    rosterHome H i x ↔ x∈guestSites H i := by
  unfold rosterHome guestSites
  constructor
  · rintro ⟨h,m,hi,hx⟩
    exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨m,decide_eq_true hi⟩,hx⟩
  · intro m
    obtain ⟨h,hm,hx⟩ := List.mem_map.mp m
    exact ⟨h,(List.mem_filter.mp hm).1,of_decide_eq_true (List.mem_filter.mp hm).2,hx⟩

theorem SkeletonRun.guest_chronology {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo A B} (run : SkeletonRun P todo A B) :
    B.reverse.map HubPlacement.guest=A.reverse.map HubPlacement.guest++todo := by
  induction run with
  | nil => simp
  | cons _ _ _ ih =>
    rw [ih]
    simp [addSkeleton,List.reverse_cons,List.map_append,List.append_assoc]

theorem GreedyHubRun.request_chronology {H B : List (HubPlacement v g)} {R : List (HubRequest g)}
    {eligible : List (HubPlacement v g)→Fin g→List (Fin v)}
    (run : GreedyHubRun eligible H R B) :
    B.reverse.map (fun u => (u.guest,u.pins))=H.reverse.map (fun u => (u.guest,u.pins))++R := by
  induction run with
  | done => simp
  | place hg hp pass least next ih =>
    rw [ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc,hg,hp]

/-- All skeleton edges (including adjacent genuine hubs) have
separate physical ownership across guests. -/
theorem SkeletonRun.unique_combined_pairs {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo B} (run : SkeletonRun P todo [] B)
    (old : UniqueGuestPairs H) : UniqueGuestPairs (H++B) := by
  intro i j x y ij xy m n u w
  rw [←roster_home_iff_sites] at m n u w
  have split (i x) : rosterHome (H++B) i x→rosterHome H i x∨rosterHome B i x := by
    rintro ⟨h,inH,gi,si⟩
    exact (List.mem_append.mp inH).elim (fun inH => .inl ⟨h,inH,gi,si⟩)
      (fun inB => .inr ⟨h,inB,gi,si⟩)
  rcases split i x m with hx|hx
  · rcases split i y n with hy|hy
    · rcases split j x u with gu|gu
      · rcases split j y w with gw|gw
        · exact old i j x y ij xy ((roster_home_iff_sites ..).mp hx)
            ((roster_home_iff_sites ..).mp hy) ((roster_home_iff_sites ..).mp gu)
            ((roster_home_iff_sites ..).mp gw)
        · exact run.no_copair ij.symm xy.symm gw u n m
      · exact run.no_copair ij.symm xy gu w m n
    · exact run.no_copair ij xy.symm hy m w u
  · exact run.no_copair ij xy hx n u w

end PinMerge
end BHPT.AtomPrep
