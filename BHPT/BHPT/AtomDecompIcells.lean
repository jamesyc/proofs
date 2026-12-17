module
public import BHPT.AtomDecompIroles
public import BHPT.AtomBulkFinishSites
public import BHPT.StockConcentration

@[expose] public section

/-! Exact, pre-placement bijection between marked free cells and
request endpoints. Opposite cells have different job indices. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase
variable {g K n w l N : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l N) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))

theorem tip_live (t : Tip C) :
    ∃ a : (S.trim C high ok).body.Cell, (S.trim C high ok).body.cell a=site C t := by
  obtain ⟨⟨i,r⟩,u⟩ := t
  obtain ⟨A,Z,p,q,_⟩ := S.endpoints C high ok i r
  cases u
  · obtain ⟨b,_,j,e⟩ := (S.trim C high ok).endpoint_cell p
    exact ⟨⟨b,j⟩,e⟩
  · obtain ⟨b,_,j,e⟩ := (S.trim C high ok).endpoint_cell q
    exact ⟨⟨b,j⟩,e⟩

noncomputable def locator (t : Tip C) :=
  Classical.choose (S.tip_live C high ok t)

theorem located (t : Tip C) :
    (S.trim C high ok).body.cell (S.locator C high ok t)=site C t :=
  Classical.choose_spec (S.tip_live C high ok t)

theorem locator_injective {t r} (h : S.locator C high ok t=S.locator C high ok r) : t=r :=
  site_injective C ((S.located C high ok t).symm.trans
    ((congrArg _ h).trans (S.located C high ok r)))

theorem split_jobs (t : Ticket C) :
    (S.locator C high ok (t,false)).1≠(S.locator C high ok (t,true)).1 := by
  let R := S.trim C high ok
  obtain ⟨i,r⟩ := t
  obtain ⟨A,Z,p,q,ne⟩ := S.endpoints C high ok i r
  obtain ⟨a,e,x,u⟩ := R.endpoint_cell p
  obtain ⟨b,f,y,v⟩ := R.endpoint_cell q
  have l : S.locator C high ok (⟨i,r⟩,false)=⟨a,x⟩ :=
    R.cell_injective ((S.located C high ok _).trans u.symm)
  have d : S.locator C high ok (⟨i,r⟩,true)=⟨b,y⟩ :=
    R.cell_injective ((S.located C high ok _).trans v.symm)
  rw [l,d]
  intro h
  exact ne (eq_of_heq (Sigma.mk.inj (e.symm.trans ((congrArg R.body.job h).trans f))).2)

open scoped Classical in
noncomputable def flagged (z : (S.trim C high ok).body.Cell) : Bool :=
  decide (Designated (C ((S.trim C high ok).body.cell z).1)
    ((S.trim C high ok).body.cell z).2)

theorem flags (z : (S.trim C high ok).body.Cell) :
    S.flagged C high ok z=true ↔ ∃ t, S.locator C high ok t=z := by
  classical
  rw [flagged,decide_eq_true_eq,site_iff]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,(S.trim C high ok).cell_injective ((S.located C high ok _).trans h)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,(S.located C high ok t).symm⟩

noncomputable def cells : List (S.trim C high ok).body.Cell :=
  let R := S.trim C high ok
  (List.finRange R.body.jobs.length).flatMap fun a =>
    (List.finRange (R.body.job a).2.free.length).map (Sigma.mk a)

theorem cell_mem (z) : z∈S.cells C high ok :=
  List.mem_flatMap.mpr ⟨z.1,List.mem_finRange _,List.mem_map.mpr ⟨z.2,List.mem_finRange _,rfl⟩⟩

theorem cells_nd : (S.cells C high ok).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun _ _ ne eq => by cases eq; exact ne rfl)
      (List.nodup_finRange _)
  · exact (List.nodup_finRange _).imp (fun ne x hx y hy eq => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

theorem cell_perm : ((tipList C).map (S.locator C high ok)).Perm
    ((S.cells C high ok).filter (S.flagged C high ok)) := by
  apply (List.perm_ext_iff_of_nodup
    (List.pairwise_map.mpr ((tip_nodup C).imp (fun ne e => ne (S.locator_injective C high ok e))))
    ((S.cells_nd C high ok).filter _)).mpr
  intro z
  simp only [List.mem_map,List.mem_filter,S.flags,S.cell_mem,tip_mem,true_and]

theorem cell_count :
    ((S.cells C high ok).filter (S.flagged C high ok)).length=tipsDue C := by
  rw [←(S.cell_perm C high ok).length_eq,List.length_map,tip_count]

theorem cell_sum (score : (S.trim C high ok).body.Cell→Rat) :
    (((S.cells C high ok).filter (S.flagged C high ok)).map score).sum =
    ((tipList C).map fun t => score (S.locator C high ok t)).sum := by
  simpa only [List.map_map,Function.comp_def] using
    Nibble.rat_sum_perm (S.cell_perm C high ok).symm score

variable (I : S.D.Installed N)

noncomputable def mark : BulkMark ((S.trim C high ok).templates I) :=
  fun a t => S.flagged C high ok ⟨a,t⟩

theorem mark_iff (a t) : S.mark C high ok I a t=true ↔
    ∃ u : Tip C, S.locator C high ok u=⟨a,t⟩ :=
  S.flags C high ok _

theorem tip_guest (t : Tip C) :
    ((S.trim C high ok).templates I (S.locator C high ok t).1).guest=t.1.1 :=
  congrArg Sigma.fst (S.located C high ok t)

end BHPT.AtomPrep.Parity.Program
