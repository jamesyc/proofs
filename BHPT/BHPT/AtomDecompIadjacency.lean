module
public import BHPT.AtomDecompIcells

@[expose] public section

/-! A marked free name has one surviving edge and is not a port.
The neighbor receiving a final transition is itself unmarked. -/
namespace BHPT.AtomPrep.Decomp.Forced
open PathCase
variable {K : Nat} {T : Tree} (D : Forced T K) {B : BarePacking T}
    (C : CropPlan B) (high : 2≤D.hubCut) (ok : D.Allowed C)
    {A : OriginalAtom T K}

theorem end_eligible {x} (m : A∈(D.trimRow C high ok).jobs)
    (hx : x∈A.free) (mark : Designated C x) : (D.trimRow C high ok).EndSite x A := by
  obtain ⟨a,d⟩ := mark
  obtain ⟨H,Z,p,q,_⟩ := D.ends C high ok a
  rcases d with rfl|rfl
  · exact (D.trimRow C high ok).jobs_unique _ p.1 A m _ p.2.1 hx ▸ p
  · exact (D.trimRow C high ok).jobs_unique _ q.1 A m _ q.2.1 hx ▸ q

theorem boundary_free (m : A∈(D.trimRow C high ok).jobs) (p : Fin A.fixed.length) :
    ¬Designated C (A.free.get (A.child p)) := by
  intro d
  let R := D.trimRow C high ok
  obtain ⟨y,ym,_,one⟩ := (D.end_eligible C high ok m (List.get_mem _ _) d).2.2
  have live := fun t => R.safe (A.fixed.get p) t (R.fixed m (List.get_mem _ p))
  have eq := one _ (T.graph.adj_symm (A.child_adj p)) live
  exact A.fresh _ ym (eq ▸ A.fixed.get_mem p)

theorem end_edge (m : A∈(D.trimRow C high ok).jobs)
    (t : Fin A.free.length) (mark : Designated C (A.free.get t)) :
    ∃ u : Fin A.free.length, ¬Designated C (A.free.get u) ∧
      A.localGraph.Adj t u ∧ ∀ v,A.localGraph.Adj t v→v=u := by
  obtain ⟨p,mp,e,only⟩ := (D.end_eligible C high ok m (List.get_mem _ _) mark).2.2
  obtain ⟨y,a,k,w⟩ := has_unmarked_neighbor C mark
  have eq := only y a k
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp mp
  refine ⟨u,eq ▸ w,A.local_adj.mpr e,?_⟩
  intro v ev
  exact get_inj A.freeDistinct (only _ (A.local_adj.mp ev)
    ((D.trimRow C high ok).live m (List.get_mem _ v)).2)

end BHPT.AtomPrep.Decomp.Forced

namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase
variable {g K w l N : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l N) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))

theorem nonport (a : Fin (S.trim C high ok).body.jobs.length)
    (p : Fin ((S.trim C high ok).body.job a).2.fixed.length) :
    S.flagged C high ok ⟨a,((S.trim C high ok).body.job a).2.child p⟩=false := by
  let R := S.trim C high ok
  let i := (R.body.job a).1
  rw [flagged,decide_eq_false_iff_not]
  exact (S.plans i).boundary_free (C i) (Nat.le_trans high (S.priced i).lower)
    (ok i) (R.body.job_mem a) p

theorem leaf_cell (a : Fin (S.trim C high ok).body.jobs.length)
    (t : Fin ((S.trim C high ok).body.job a).2.free.length)
    (m : S.flagged C high ok ⟨a,t⟩=true) :
    let A := ((S.trim C high ok).body.job a).2
    ∃ u : Fin A.free.length, S.flagged C high ok ⟨a,u⟩=false ∧
      A.localGraph.Adj t u ∧ ∀ v,A.localGraph.Adj t v→v=u := by
  let R := S.trim C high ok
  let i := (R.body.job a).1
  classical
  obtain ⟨u,um,edge,one⟩ := (S.plans i).end_edge (C i)
    (Nat.le_trans high (S.priced i).lower) (ok i) (R.body.job_mem a) t (of_decide_eq_true m)
  exact ⟨u,decide_eq_false um,edge,one⟩

theorem rootable (a : Fin (S.trim C high ok).body.jobs.length) :
    ∃ t : Fin ((S.trim C high ok).body.job a).2.free.length,
      S.flagged C high ok ⟨a,t⟩=false := by
  let t : Fin ((S.trim C high ok).body.job a).2.free.length :=
    ⟨0,((S.trim C high ok).body.job a).2.positive⟩
  cases h : S.flagged C high ok ⟨a,t⟩
  · exact ⟨t,h⟩
  · obtain ⟨u,d,_⟩ := S.leaf_cell C high ok a t h
    exact ⟨u,d⟩

theorem tip_parent_exists (t : Tip C) :
    let e := S.locator C high ok t
    let A := ((S.trim C high ok).body.job e.1).2
    ∃ u : Fin A.free.length, S.flagged C high ok ⟨e.1,u⟩=false ∧
      A.localGraph.Adj e.2 u ∧ ∀ v,A.localGraph.Adj e.2 v→v=u :=
  S.leaf_cell C high ok _ _ ((S.flags C high ok _).mpr ⟨t,rfl⟩)

noncomputable def tip_parent (t : Tip C) :=
  Classical.choose (S.tip_parent_exists C high ok t)

noncomputable def parent_cell (t : Tip C) : (S.trim C high ok).body.Cell :=
  ⟨(S.locator C high ok t).1,S.tip_parent C high ok t⟩

theorem parent_free (t : Tip C) : S.flagged C high ok (S.parent_cell C high ok t)=false :=
  (Classical.choose_spec (S.tip_parent_exists C high ok t)).1

theorem parent_unique (t : Tip C) :
    let e := S.locator C high ok t
    let A := ((S.trim C high ok).body.job e.1).2
    ∀ z, A.localGraph.Adj e.2 z ↔ z=S.tip_parent C high ok t :=
  fun _ => ⟨(Classical.choose_spec (S.tip_parent_exists C high ok t)).2.2 _,
    fun h => h.symm ▸ (Classical.choose_spec (S.tip_parent_exists C high ok t)).2.1⟩

end BHPT.AtomPrep.Parity.Program
