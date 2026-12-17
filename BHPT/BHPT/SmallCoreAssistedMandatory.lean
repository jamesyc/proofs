module
public import BHPT.SmallCoreAssistedSeed

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Pay one genuinely available good-single head at every required
center (including a possible outside site). The head palette already
excludes all future guard pairs; these mandatory edges therefore
cannot invalidate their two-neighbor invariant. -/
theorem force_centers {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph H old) (C : List (Fin T.order))
    (offers : Fin T.order→List (Fin w)) (stockND : ∀ u∈C,(offers u).Nodup)
    (used : List (Fin w)) (usedND : used.Nodup)
    (room : ∀ u∈C,C.length+used.length≤(offers u).length)
    (edge : ∀ u∈C,∀ y∈offers u,A.Adj (P.image u) y) :
    ∃ R : List (Fin T.order×Fin w),
      R.map Prod.fst=C ∧ (R.map Prod.snd++used).Nodup ∧
      ∀ a∈R,a.2∈offers a.1 ∧ A.Adj (P.image a.1) a.2 := by
  induction C generalizing used with
  | nil => exact ⟨[],rfl,usedND,by simp⟩
  | cons u tail ih =>
    have le := room u List.mem_cons_self
    have strict : used.length<(offers u).length := by
      simp only [List.length_cons] at le
      omega
    obtain ⟨z,zm,zf⟩ := remaining_ticket (offers u) used (stockND u List.mem_cons_self) strict
    obtain ⟨res,he,nd,ok⟩ := ih
      (fun v hm => stockND v (List.mem_cons_of_mem _ hm)) (z::used)
      (List.nodup_cons.mpr ⟨zf,usedND⟩)
      (fun v vm => by
        have earlier := room v (List.mem_cons_of_mem _ vm)
        simp only [List.length_cons] at *
        omega) (fun v vm => edge v (List.mem_cons_of_mem _ vm))
    refine ⟨(u,z)::res,by simp [he],?_,?_⟩
    · simp only [List.map_cons]
      have e := (List.perm_append_comm (l₁:=[z]) (l₂:=res.map Prod.snd)).append_right used
      exact e.nodup_iff.mpr (by simpa only [List.append_assoc,List.singleton_append] using nd)
    · intro a am
      exact (List.mem_cons.mp am).elim
        (fun eq => eq.symm ▸ ⟨zm,edge u List.mem_cons_self z zm⟩) (ok a)

theorem usage_ones {α β : Type} [DecidableEq α] (L : List (α×β))
    (nd : (L.map Prod.fst).Nodup) (u : α) : usage L u≤1 := by
  induction L with
  | nil => simp [usage]
  | cons x L ih =>
    have pair := List.nodup_cons.mp (show (x.1::L.map Prod.fst).Nodup from nd)
    rw [usage_cons]
    by_cases he : x.1=u
    · have empty : L.filter (fun a => decide (a.1=u))=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hm
        obtain ⟨inL,own⟩ := List.mem_filter.mp hm
        exact pair.1 (List.mem_map.mpr ⟨p,inL,
          (show p.1=u from of_decide_eq_true own).trans he.symm⟩)
      simp [he,usage,empty]
    · have p := ih pair.2
      simpa [he] using p

end BHPT.SmallCore.Assisted
