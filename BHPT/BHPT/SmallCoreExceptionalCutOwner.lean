module
public import BHPT.SmallCoreExceptionalCyclicGroup
public import BHPT.SmallCoreForestResumeNative

@[expose] public section

namespace BHPT.SmallCore.ExceptionalCyclic
open Assisted

private theorem physical_pair {e f : Edge w} {x y : Fin w}
    (a : endpoint e x) (b : endpoint e y) (c : endpoint f x) (d : endpoint f y) (ne : x≠y) : e=f := by
  have ordered (e : Edge w) : e.low.val<e.high.val := e.property
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
  all_goals first
    | exact False.elim (ne (a.trans b.symm))
    | exact False.elim (ne (c.trans d.symm))
    | exact Subtype.ext (Prod.ext (a.symm.trans c) (b.symm.trans d))
    | exact Subtype.ext (Prod.ext (b.symm.trans d) (a.symm.trans c))
    | have L := ordered e; have M := ordered f
      rw [←a,←b] at L <;> rw [←c,←d] at M <;> omega

namespace OriginalCyclicReceipt
variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
  {f : PartialEmbedding T.graph H old} {head : Fin p→Fin w}
  {site : Fin J→Fin T.order} {jp : 0<J} (R : OriginalCyclicReceipt (A:=A) f head site jp)
  (live : ∀ j,site j∈old)

private abbrev full := old++(List.finRange p).map R.leaf

private theorem suffix_names (e : Edge T.order)
    (src : e∈PartialEmbedding.ownedSource T.graph (R.full) (PartialEmbedding.resumeOwner old)) :
    ∃ h : Fin p,(e.low=site (phase jp h) ∧ e.high=R.leaf h) ∨
      (e.high=site (phase jp h) ∧ e.low=R.leaf h) := by
  have eq := PartialEmbedding.mem_ownedSource.mp src
  have keep : ¬(e.low∈old ∧ e.high∈old) := by
    simpa only [PartialEmbedding.resumeOwner,Bool.not_eq_true',decide_eq_false_iff_not] using eq.2.2.2
  have ed : T.graph.Adj e.low e.high := ⟨e,eq.1,.inl ⟨rfl,rfl⟩⟩
  by_cases hi : e.high∈old
  · obtain ⟨h,_,name⟩ := List.mem_map.mp ((List.mem_append.mp eq.2.1).resolve_left (fun h => keep ⟨h,hi⟩))
    have t := withheld_only_parent T.graph (site (phase jp h)) (R.leaf h) e.high (R.parent h) (name.symm ▸ ed)
    exact ⟨h,.inr ⟨t,name.symm⟩⟩
  · obtain ⟨h,_,name⟩ := List.mem_map.mp ((List.mem_append.mp eq.2.2.1).resolve_left hi)
    have t := withheld_only_parent T.graph (site (phase jp h)) (R.leaf h) e.low (R.parent h)
      (name.symm ▸ T.graph.adj_symm ed)
    exact ⟨h,.inl ⟨t,name.symm⟩⟩

include live

private theorem suffix_ports (e : PartialEmbedding.OwnedSource T.graph (R.full) (PartialEmbedding.resumeOwner old)) :
    ∃ h : Fin p,endpoint (R.out.transport e) (f.image (site (phase jp h))) ∧
      endpoint (R.out.transport e) (head h) := by
  obtain ⟨h,eq⟩ := R.suffix_names e.val e.property
  have a := R.extendsOld _ (live (phase jp h))
  have b := R.assigned h
  have c := R.out.transport_ends e
  unfold endpoint
  exact ⟨h,by rcases eq with ⟨first,last⟩|⟨first,last⟩ <;> rcases c with ⟨u,v⟩|⟨u,v⟩ <;> grind⟩

/-- Every auxiliary cut payment is precisely the new original edge of
the very same receipt. This common interface applies to both the cyclic
and spread factorizations and is independent of how the layer was chosen. -/
theorem suffix_payment_exact :
    (R.out.payment (PartialEmbedding.resumeOwner old)).Perm R.paid := by
  apply (List.perm_ext_iff_of_nodup (R.out.payment_nodup _) R.paidND).mpr
  intro e
  constructor
  · intro seen
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp seen
    exact (R.exactEdges _).mpr (R.suffix_ports live s)
  · intro seen
    obtain ⟨h,hx,hy⟩ := (R.exactEdges _).mp seen
    have root : site (phase jp h)∈R.full := List.mem_append_left _ (live _)
    have leaf : R.leaf h∈R.full := List.mem_append_right _
      (List.mem_map.mpr ⟨h,List.mem_finRange _,rfl⟩)
    have adj := (withheld_degree _ _ _ (R.parent h)).2
    obtain ⟨s,sm,ends⟩ := adj
    have own : s∈PartialEmbedding.ownedSource T.graph (R.full) (PartialEmbedding.resumeOwner old) := by
      apply PartialEmbedding.mem_ownedSource.mpr
      rcases ends with ⟨a,b⟩|⟨a,b⟩
      · refine ⟨sm,a ▸ root,b ▸ leaf,?_⟩
        simp [PartialEmbedding.resumeOwner,←b,R.new]
      · refine ⟨sm,b ▸ leaf,a ▸ root,?_⟩
        simp [PartialEmbedding.resumeOwner,←b,R.new]
    let a : PartialEmbedding.OwnedSource T.graph (R.full) (PartialEmbedding.resumeOwner old) := ⟨s,own⟩
    have ao := R.out.transport_ends a
    have left := R.extendsOld _ (live (phase jp h))
    have right := R.assigned h
    have both : endpoint (R.out.transport a) (f.image (site (phase jp h))) ∧
        endpoint (R.out.transport a) (head h) := by
      change ((R.out.transport a).low=R.out.image s.low ∧ (R.out.transport a).high=R.out.image s.high) ∨
        ((R.out.transport a).high=R.out.image s.low ∧ (R.out.transport a).low=R.out.image s.high) at ao
      unfold endpoint
      rcases ends with ⟨x,y⟩|⟨x,y⟩ <;> rcases ao with ⟨xl,yl⟩|⟨xr,yr⟩ <;> grind
    have ne : f.image (site (phase jp h))≠head h := fun eq =>
      R.new h ((R.out.injectiveOn root leaf (left.trans (eq.trans right.symm))) ▸ live _)
    exact (physical_pair hx hy both.1 both.2 ne).symm ▸
      (show R.out.transport a∈R.out.payment (PartialEmbedding.resumeOwner old) from
        List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩)

end OriginalCyclicReceipt
end BHPT.SmallCore.ExceptionalCyclic
