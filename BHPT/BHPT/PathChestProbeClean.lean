module
public import BHPT.PathChestProbeHosts

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


theorem apart_line (c : Role) {p q : Site b} (ne : p.2≠q.2) (i : Fin b)
    (x : BulkSite (hostOrder b) m n)
    (l : (tap L owner n (aimed c p)).contact i=some x)
    (r : (tap L owner n (aimed c q)).contact i=some x) : False := by
  obtain ⟨_,_,u⟩ := tag_line L owner n c p i
  obtain ⟨_,_,w⟩ := tag_line L owner n c q i
  rw [u] at l
  rw [w] at r
  rcases two_lines l r with h|h
  · exact ne (position_eq h.1)
  · exact ne ((position_eq h.1).trans (position_eq h.2))

theorem apart_guest (c : Role) (s : Fin j) (p : Site b) (i : Fin b)
    (x : BulkSite (hostOrder b) m n)
    (l : (tap L owner n (guestWord s c)).contact i=some x)
    (r : (tap L owner n (aimed c p)).contact i=some x) : False := by
  obtain ⟨_,_,u⟩ := tag_line L owner n c p i
  rw [u] at r
  cases c
  case z => exact nomatch l
  all_goals
    cases w : owner s
    · simp [guestWord,tap,w,Wire.skip] at l
    · simp [guestWord,tap,w,row] at l
      subst x
      exact no_line_slot r

theorem host_clean {B : List (Site b)} (c : Role) (nd : (B.map Prod.snd).Nodup)
    (i : Fin b) :
    (B.map (aimed (j:=j) c)).Pairwise (fun a u => ∀ x,
      (tap L owner n a).contact i=some x → (tap L owner n u).contact i≠some x) := by
  rw [List.pairwise_map]
  exact (List.pairwise_map.mp nd).imp fun h => apart_line c h i

theorem required_clean (h : Required V) (i : Fin b) :
    (term (V.map (tap L owner n)) i).Nodup := by
  apply from_terms
  obtain ⟨c,B,e,q⟩ := h
  rcases q with rfl|⟨s,_,rfl⟩
  · exact host_clean c e.2.1 i
  refine List.pairwise_cons.mpr ⟨?_,host_clean c e.2.1 i⟩
  intro u hu
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
  exact apart_guest c s p i

end BHPT.PathCase.StageG
