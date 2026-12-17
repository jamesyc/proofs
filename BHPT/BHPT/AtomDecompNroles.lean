module
public import BHPT.AtomDecompNledger
public import BHPT.AtomBulkFinishPrimary

@[expose] public section

/-! The cost of a local site is one plus its genuine ordinary degree.
We include both possible external edges, hence also the secondary
attachment even when estimating an internal-edge-only observable. -/
namespace BHPT.AtomPrep
open Decomp
variable {T : Tree} {K v g : Nat}

namespace AtomTemplate
variable (S : AtomTemplate v g)

def siteWeight (x : Fin S.free) := 1+S.graph.degree (Fin.castAdd S.fixed x)
def rowWeight := ((List.finRange S.free).map S.siteWeight).sum

theorem incidence_bound :
    S.rowWeight≤S.free+2*S.graph.edges.length := by
  unfold rowWeight siteWeight
  rw [Graph.sum_map_add,DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange]
  refine Nat.add_le_add_left ?_ _
  rw [←S.graph.degree_sum (List.finRange _) (List.nodup_finRange _)
    (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)]
  exact Tariff.inject (List.nodup_finRange _) (List.finRange _) (Fin.castAdd S.fixed)
    _ _ (fun _ _ => List.mem_finRange _)
    (fun _ _ _ _ e => Fin.ext (congrArg (fun z : Fin (S.free+S.fixed) => z.val) e)) (fun _ _ => Nat.le_refl _)

theorem exposure_cap (pos : 0<S.free) (few : S.fixed≤2)
    (small : S.free≤K) (tree : S.graph.edges.length+1=S.free+S.fixed) :
    S.rowWeight≤5*K := by
  have h := S.incidence_bound
  omega

end AtomTemplate

namespace RootedBulk
variable {S : AtomTemplate v g} (R : RootedBulk S)

theorem two_of_special {x} (s : R.Special x) : 2≤S.fixed := by
  obtain ⟨e,_,h,_,ne⟩ := s
  have b := e.high.isLt
  have a := R.index (by omega)
  omega

open Classical in
noncomputable def specialWeight :=
  ((List.finRange S.free).map fun x => if R.Special x.val then S.siteWeight x else 0).sum

theorem special_bound (few : S.fixed≤2) (L : Nat) (cap : ∀ x,S.siteWeight x≤1+L) :
    R.specialWeight≤if 2≤S.fixed then 1+L else 0 := by
  classical
  let test := fun x : Fin S.free => decide (R.Special x.val)
  have d : ((List.finRange S.free).filter test).Nodup := (List.nodup_finRange _).filter _
  have recov (x) (h : x∈(List.finRange S.free).filter test) : R.Special x.val :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have hk := length_one d (fun x m y n =>
    Fin.ext (R.special_unique few (recov x m) (recov y n)))
  have h := Tariff.masked_bound (List.finRange S.free) (fun x => R.Special x.val)
    S.siteWeight (1+L) (fun x _ => cap x)
  apply Nat.le_trans h
  by_cases b : 2≤S.fixed
  · rw [ite_eq_left b]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hk) (Nat.le_of_eq (Nat.mul_one _))
  · have no : (List.finRange S.free).filter test=[] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun x m => b (R.two_of_special (recov x m)))
    rw [ite_eq_right b]
    change (1+L)*((List.finRange S.free).filter test).length≤_
    rw [no,List.length_nil,Nat.mul_zero]
    exact Nat.le_refl _

end RootedBulk

namespace OriginalAtom
variable (A : OriginalAtom T K)

theorem graph_size : A.graph.edges.length+1=A.free.length+A.fixed.length := by
  have h := atom_tree_graph_edges A.tree A.ports A.ports_nd
  have q : A.ports.length=A.fixed.length := by rw [ports,List.length_map,List.length_finRange]
  exact h.trans (congrArg (Nat.add A.tree.order) q)

theorem template_weight (i : Fin g) (label : Fin T.order→Fin v)
    (s : Fin v→Bool) (d : Edge v→Bool) :
    (A.template i label s d).rowWeight≤5*K :=
  (A.template i label s d).exposure_cap A.positive A.boundary A.small A.graph_size

theorem original_degree (x : Fin (A.tree.order+A.fixed.length)) :
    A.graph.degree x≤T.graph.degree (A.embed.toFun x) := by
  change (A.graph.edges.filter (Graph.incident x)).length ≤
    (T.graph.edges.filter (Graph.incident (A.embed.toFun x))).length
  apply inject_bound (A.graph.nodup.filter _) _ (fun e f => Edge.map A.embed e=f)
  · intro e m
    obtain ⟨live,h⟩ := List.mem_filter.mp m
    refine ⟨_,List.mem_filter.mpr ⟨A.original live,?_⟩,rfl⟩
    rcases (show x=e.low ∨ x=e.high from of_decide_eq_true h) with l|r
    · subst x
      unfold Edge.map Edge.ofDistinct
      split <;> simp [Graph.incident,Edge.low,Edge.high]
    · subst x
      unfold Edge.map Edge.ofDistinct
      split <;> simp [Graph.incident,Edge.low,Edge.high]
  · exact fun _ _ _ _ _ _ a b => Leaf.map_edge_inj _ (a.trans b.symm)

theorem site_weight (i : Fin g) (label : Fin T.order→Fin v)
    (s : Fin v→Bool) (d : Edge v→Bool) (x : Fin A.free.length) :
    (A.template i label s d).siteWeight x≤1+T.graph.degree (A.free.get x) :=
  Nat.add_le_add_left (Nat.le_trans (A.original_degree (Fin.castAdd A.fixed.length x))
    (Nat.le_of_eq (congrArg T.graph.degree (A.free_at x)))) 1

theorem row_debit (i : Fin g) (label : Fin T.order→Fin v)
    (s : Fin v→Bool) (d : Edge v→Bool) :
    (A.template i label s d).rowWeight≤(A.free.map fun p => 1+T.graph.degree p).sum := by
  exact Tariff.inject (List.nodup_finRange A.free.length) A.free A.free.get
    (A.template i label s d).siteWeight _ (fun _ _ => List.get_mem _ _)
    (fun _ _ _ _ => get_inj A.freeDistinct) (fun x _ => A.site_weight i label s d x)

end OriginalAtom

end BHPT.AtomPrep
