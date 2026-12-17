module
public import BHPT.PathCChronological
public import BHPT.PathCaseCSelection

@[expose] public section

/-! Actual free rows and columns after the two C sweeps. Charge columns
to visits; charge rows to interior visits only, as both installed endpoints
were already forbidden. The discarded special site is charged separately. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

private theorem edits_bound {α : Type} {W K : List α}
    (nd : W.Nodup) (f g : α → Bool) (charged : ∀ x∈W,f x≠g x→x∈K) :
    edits W f g≤K.length := by
  rw [edits,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro x h
  exact charged x (List.mem_filter.mp h).1 (by simpa using (List.mem_filter.mp h).2)

theorem Sweep.free_changed (raw : Fin m → Fin (hostOrder b) → Bool)
    {i : Fin m} {x : Fin (hostOrder b)} (h : raw i x≠S.afterFree L raw i x) :
    raw i x=true ∧ (S.occupied i x ∨ x=L.special) := by
  have rawtrue : raw i x=true := by
    cases e : raw i x
    · exact False.elim (h (by simp [Sweep.afterFree,e]))
    · rfl
  refine ⟨rawtrue,?_⟩
  by_cases same : x=L.special
  · exact .inr same
  · classical
    by_cases occ : S.occupied i x
    · exact .inl occ
    · exact False.elim (h (rawtrue.trans ((S.afterFree_true raw i x).mpr ⟨rawtrue,occ,same⟩).symm))

theorem Sweep.column_edits (raw : Fin m → Fin (hostOrder b) → Bool)
    (x : Fin (hostOrder b)) (away : x≠L.special) :
    edits (List.finRange m) (fun i => raw i x) (fun i => S.afterFree L raw i x) ≤
      column (visits (Work.entries S.bills)) x := by
  refine Nat.le_trans (edits_bound (K:=users (Work.entries S.bills) x)
    (List.nodup_finRange _) _ _ ?_) (users_length _ _)
  intro i _ diff
  exact (guestBan_user _ i x).mp ((S.mem_bannedSites i x).mpr
    ((S.free_changed raw diff).2.resolve_right away))

theorem Sweep.two_column_edits {T : Sweep A}
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (raw : Fin m → Fin (hostOrder b) → Bool) (x : Fin (hostOrder b)) (away : x≠L.special)
    {r s : Nat}
    (old : column (visits (Work.entries S.bills)) x≤r)
    (new : column (visits (Work.entries P)) x≤s) :
    edits (List.finRange m) (fun i => raw i x) (fun i => T.afterFree L raw i x) ≤ r+s := by
  have h := T.column_edits (L:=L) raw x away
  have eq : visits (Work.entries (P.map (Work.Bill.lift S.remainder_sub))) =
      visits (Work.entries P) := by
    simp only [visits,Work.entries,List.flatMap_map,List.map_map,Function.comp_def]
    rfl
  rw [bills,Work.entries,List.map_append,visits,List.flatMap_append] at h
  change edits _ _ _ ≤ column (visits (Work.entries S.bills) ++
    visits (Work.entries (P.map (Work.Bill.lift S.remainder_sub)))) x at h
  rw [eq,column,List.countP_append] at h
  exact Nat.le_trans h (Nat.add_le_add old new)

/-- J₀ guests untouched by the matched sweep retain the same eligible
paired indices, so the early D supply can be reused without an edit loss. -/
theorem Sweep.untouched_row {T : Sweep A}
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (raw : Fin m → Fin (hostOrder b) → Bool) (i : Fin m)
    (untouched : ∀ p∈P,p.job.guest≠i) :
    T.afterFree L raw i=S.afterFree L raw i := by
  have old (x : Fin (hostOrder b)) : T.occupied i x ↔ S.occupied i x := by
    constructor
    · rintro ⟨p,hp,row,k,site⟩
      rw [bills] at hp
      rcases List.mem_append.mp hp with hp|hp
      · exact ⟨p,hp,row,k,site⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact False.elim (untouched q hq row)
    · rintro ⟨p,hp,row,k,site⟩
      exact ⟨p,bills.symm ▸ List.mem_append_left _ hp,row,k,site⟩
  funext x
  have h : T.afterFree L raw i x = true ↔ S.afterFree L raw i x = true := by
    rw [T.afterFree_true,S.afterFree_true,old]
  exact Bool.eq_iff_iff.mpr h

namespace Interior

variable {v g : Nat} {G H : Graph v}

def sites (P : Work.Bill (G:=G) (g:=g)) : List (Fin v) :=
  (List.finRange (P.job.length-1)).map fun a =>
    P.walk.site ⟨a.val+1,by have h := a.isLt; omega⟩

theorem exact_sites (P : Work.Bill (G:=G) (g:=g)) (x : Fin v) :
    x∈sites P ↔ P.walk.interior x := by
  unfold sites Run.interior
  constructor
  · rintro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨a.val+1,by have h := a.isLt; omega⟩,by dsimp; omega,by have h := a.isLt; dsimp; omega,rfl⟩
  · rintro ⟨a,h,j,rfl⟩
    let c : Fin (P.job.length-1) := ⟨a.val-1,by omega⟩
    exact List.mem_map.mpr ⟨c,List.mem_finRange c,congrArg P.walk.site (Fin.ext (by
      change a.val-1+1=a.val
      omega))⟩

def guest (P : List (Work.Bill (G:=G) (g:=g))) (i : Fin g) : List (Fin v) :=
  (P.filter fun A => A.job.guest == i).flatMap sites

theorem len_guest (P : List (Work.Bill (G:=G) (g:=g))) (i : Fin g) (k j : Nat)
    (run : ∀ p∈P,p.job.length-1≤k) (quota : (P.filter (fun A => A.job.guest==i)).length≤j) :
    (guest P i).length≤j*k := by
  rw [guest,List.length_flatMap]
  have h := DegreeLedger.sum_map_le (P.filter (fun A => A.job.guest==i))
    (fun A => (sites A).length) (fun _ => k) (fun A h => by
      simpa [sites] using run A (List.mem_filter.mp h).1)
  rw [DegreeLedger.sum_map_const,Nat.mul_comm] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right k quota)

theorem guest_append (P Q : List (Work.Bill (G:=G) (g:=g))) (i : Fin g) :
    guest (P++Q) i = guest P i++guest Q i := by
  simp [guest,List.filter_append,List.flatMap_append]

theorem guest_lift (P : List (Work.Bill (G:=G) (g:=g))) (sub : G.edges ⊆ H.edges)
    (i : Fin g) : guest (P.map (Work.Bill.lift sub)) i=guest P i := by
  rw [guest,guest,List.filter_map,List.flatMap_map]
  rfl

end Interior

theorem Sweep.raw_endpoints_closed (raw : Fin m → Fin (hostOrder b) → Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (P : SweepBill A) (hp : P∈S.bills) :
    raw P.job.guest (P.walk.site 0)=false ∧
      raw P.job.guest (P.walk.site (Fin.last P.job.length))=false := by
  let a := S.labels.owner P.job
  have hit := S.listed hp
  have row : P.job.guest=a.1 := S.labels.row _ hit
  have lft : P.walk.site 0=leftEnd A a :=
    (P.fixed _ (S.labels.left _ hit).1).trans (S.labels.left _ hit).2
  have rgt : P.walk.site (Fin.last P.job.length)=rightEnd A a :=
    (P.fixed _ (S.labels.right _ hit).1).trans (S.labels.right _ hit).2
  rw [row,lft,rgt]
  exact ⟨closed _ _ ((C a.1).keeps_endpoints a.2).1,
    closed _ _ ((C a.1).keeps_endpoints a.2).2⟩

theorem Sweep.row_edits (raw : Fin m → Fin (hostOrder b) → Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin m) :
    edits (List.finRange (hostOrder b)) (raw i) (S.afterFree L raw i) ≤
      1+(Interior.guest S.bills i).length := by
  have h := @edits_bound _ (List.finRange (hostOrder b)) (L.special::Interior.guest S.bills i)
    (List.nodup_finRange _) (raw i) (S.afterFree L raw i) (fun x _ diff => by
      obtain ⟨valid,occ|special⟩ := S.free_changed raw diff
      · obtain ⟨p,hp,row,k,loc⟩ := occ
        have ep := S.raw_endpoints_closed raw closed p hp
        rw [←row,←loc] at valid
        have h0 : 0<k.val := by
          by_cases h0 : 0<k.val
          · exact h0
          · have eq : k=0 := Fin.ext (show k.val=0 by omega)
            subst k
            exact False.elim (Bool.noConfusion (valid.symm.trans ep.1))
        have h1 : k.val < p.job.length := by
          by_cases h1 : k.val < p.job.length
          · exact h1
          · have h := k.isLt
            have eq : k=Fin.last p.job.length := Fin.ext (by simp; omega)
            subst k
            exact False.elim (Bool.noConfusion (valid.symm.trans ep.2))
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,
          List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr row⟩,
          (Interior.exact_sites _ _).mpr ⟨k,h0,h1,loc⟩⟩)
      · exact List.mem_cons.mpr (.inl special))
  simpa [Nat.add_comm] using h

theorem Sweep.two_row_edits {T : Sweep A}
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (raw : Fin m → Fin (hostOrder b) → Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (i : Fin m) (firstLen secondLen firstQuota secondQuota : Nat)
    (older : ∀ p∈S.bills,p.job.length-1≤firstLen)
    (later : ∀ p∈P,p.job.length-1≤secondLen)
    (first : (S.bills.filter (fun p => p.job.guest==i)).length≤firstQuota)
    (second : (P.filter (fun p => p.job.guest==i)).length≤secondQuota) :
    edits (List.finRange (hostOrder b)) (raw i) (T.afterFree L raw i) ≤
      1+firstQuota*firstLen+secondQuota*secondLen := by
  have h := T.row_edits (L:=L) raw closed i
  rw [bills,Interior.guest_append,Interior.guest_lift,List.length_append] at h
  have a := Interior.len_guest _ _ _ _ older first
  have c := Interior.len_guest _ _ _ _ later second
  omega

end BHPT.PathCase.StageG
