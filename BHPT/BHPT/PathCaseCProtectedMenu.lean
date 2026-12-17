module
public import BHPT.PathCaseFMenu

@[expose] public section

/-! C routing with a genuinely exceptional host. A free position
never needs a new edge to an already named forbidden center
(e.g., the odd vertex has both its live path-neighbours fixed).
The argument therefore never asks for a common-neighbor count
centered at a vertex whose entire star is already reserved. -/

namespace BHPT.PathCase.PathMenu
open BHPT.SmallCore

variable {v k : Nat} (G : Graph v)

private theorem image_nodup {W : List (Fin (k+1))}
    (f : PartialEmbedding (line k) G W) (T : List (Fin (k+1)))
    (sub : T⊆W) (nd : T.Nodup) : (T.map f.image).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb ne eq => ne (f.injectiveOn (sub ha) (sub hb) eq)) nd

/-- Completion seen through clean one/two-neighbour menus. No
claim about the physical degree of an ignored center is needed. -/
theorem complete_clean (good : Fin (k+1)→Fin v→Bool)
    (avoidCenters : List (Fin v)) (todo old : List (Fin (k+1)))
    (nd : (todo++old).Nodup) (I : PartialEmbedding (line k) G old)
    (guard : ∀ i x,good i x=true → x∉avoidCenters)
    (past : ∀ i∈todo,∀ x∈old,(line k).Adj i x→I.image x∉avoidCenters)
    (room : ∀ i∈todo,∀ X : List (Fin v), X.Nodup → X.length≤2 →
      (∀ y∈X,y∉avoidCenters) → k+1<(eligible G good i X).length) :
    ∃ all : List (Fin (k+1)),∃ f : PartialEmbedding (line k) G all,
      all.Perm (todo++old) ∧ (∀ i∈old,f.image i=I.image i) ∧
      (∀ i∈todo,good i (f.image i)=true) := by
  induction todo generalizing old with
  | nil => exact ⟨old,I,by simp,fun _ _ => rfl,by simp⟩
  | cons i todo ih =>
    have i0 : i∉old := fun r => (List.nodup_cons.mp nd).1 (List.mem_append_right _ r)
    have oldD := (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.1
    let Y := (old.filter (AdjBit (line k) i)).map I.image
    have yd : Y.Nodup := image_nodup G I _ (fun _ h => (List.mem_filter.mp h).1) (oldD.filter _)
    have yl : Y.length≤2 := by
      simpa only [Y,List.length_map] using at_most_two i old oldD
    have clean (y : Fin v) (hy : y∈Y) : y∉avoidCenters := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨hx,adj⟩ := List.mem_filter.mp hx
      exact past i (by simp) x hx ((adjBit_true ..).mp adj)
    have oo := oldD.length_le_of_subset (show old⊆List.finRange (k+1) from
      fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at oo
    have wide : (old.map I.image).length<(eligible G good i Y).length := by
      rw [List.length_map]
      exact Nat.lt_of_le_of_lt oo (room i (by simp) Y yd yl clean)
    have eligND : (eligible G good i Y).Nodup := (List.nodup_finRange _).filter _
    obtain ⟨z,hz,fresh⟩ := fresh_of_length_lt eligND wide
    have g := (mem_eligible G good i Y z).mp hz
    have adj (y : Fin (k+1)) (hy : y∈old) (e : (line k).Adj i y) :
        G.Adj z (I.image y) := by
      exact g.2 _ (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,(adjBit_true ..).mpr e⟩,rfl⟩)
    let I' := I.grow i z i0 fresh adj
    have past' (u : Fin (k+1)) (hu : u∈todo) (x : Fin (k+1)) (hx : x∈i::old)
        (e : (line k).Adj u x) : I'.image x∉avoidCenters := by
      rcases List.mem_cons.mp hx with rfl|hx
      · rw [I.grow_self]
        exact guard _ _ g.1
      · rw [I.grow_old i0 fresh adj hx]
        exact past u (List.mem_cons_of_mem _ hu) x hx e
    obtain ⟨A,u,per,keep,g1⟩ := ih (i::old)
      ((List.perm_middle (a:=i)).nodup_iff.mpr nd) I' past'
      (fun z hz => room z (List.mem_cons_of_mem _ hz))
    refine ⟨A,u,per.trans (List.perm_middle (a:=i)),?_,?_⟩
    · intro a ha
      exact (keep a (List.mem_cons_of_mem _ ha)).trans (I.grow_old i0 fresh adj ha)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [keep a (by simp),I.grow_self]
        exact g.1
      · exact g1 a ha

theorem realize_clean (good : Fin (k+1)→Fin v→Bool)
    (avoidCenters : List (Fin v)) (fixed : List (Fin (k+1))) (nd : fixed.Nodup)
    (I : PartialEmbedding (line k) G fixed)
    (guard : ∀ i x,good i x=true → x∉avoidCenters)
    (past : ∀ i∉fixed,∀ y∈fixed,(line k).Adj i y→I.image y∉avoidCenters)
    (room : ∀ i∉fixed,∀ X : List (Fin v), X.Nodup → X.length≤2 →
      (∀ y∈X,y∉avoidCenters) → k+1<(eligible G good i X).length) :
    ∃ R : Run G k, (∀ i∈fixed,R.site i=I.image i) ∧ (∀ i∉fixed,good i (R.site i)=true) := by
  let T := Hall.without (List.finRange (k+1)) fixed
  have per : (T++fixed).Perm (List.finRange (k+1)) :=
    (List.perm_append_comm.trans (Hall.perm_without (List.nodup_finRange _) nd
      (fun _ _ => List.mem_finRange _)))
  obtain ⟨A,u,e,old,new⟩ := complete_clean G good avoidCenters T fixed
    (per.nodup_iff.mpr (List.nodup_finRange _)) I guard
    (fun i hi => past i (Hall.mem_without.mp hi).2)
    (fun i hi => room i (Hall.mem_without.mp hi).2)
  have cover (x : Fin (k+1)) : x∈A := (e.trans per).symm.subset (List.mem_finRange _)
  let R : Run G k :=
    ⟨u.image,fun e => u.injectiveOn (cover _) (cover _) e,
      fun i => u.adjacent (cover _) (cover _) (line_step k i)⟩
  exact ⟨R,old,fun i hi => new i (Hall.mem_without.mpr ⟨List.mem_finRange _,hi⟩)⟩

end BHPT.PathCase.PathMenu
