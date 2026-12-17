module
public import BHPT.AtomBulkFinishScoreRead

@[expose] public section

/-! # Literal incidence of each paid tuple
At a prescribed host, a fixed label costs exactly one edge and a
free label costs its genuine graph degree. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

theorem fixed_degree (A : RootedBulk S) (inc : S.freeIncident)
    (i : Fin S.fixed) : S.graph.degree (Fin.natAdd S.free i)=1 := by
  let x := Fin.natAdd S.free i
  let L := S.graph.edges.filter (fun t => decide (x=t.low ∨ x=t.high))
  have p : L.Perm [A.exterior i] := by
    apply (List.perm_ext_iff_of_nodup (S.graph.nodup.filter _) (by simp)).mpr
    intro t
    rw [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
    constructor
    · rintro ⟨m,h|h⟩
      · have u := edge_free inc t m
        rw [←h] at u
        change S.free+i.val<S.free at u
        omega
      apply (A.exterior_spec i).2.2 t m
      rw [←h]
      rfl
    rintro rfl
    exact ⟨(A.exterior_spec i).1,.inr (Fin.ext (A.exterior_spec i).2.1.symm)⟩
  exact p.length_eq

theorem image_touches (T : AtomRealization S) (t : LocalEdge S) (z : Fin v) :
    backupTouches (Edge.map T.embedding t) z=true ↔
      T.embedding.toFun t.low=z ∨ T.embedding.toFun t.high=z := by
  unfold Edge.map Edge.ofDistinct backupTouches
  split
  · exact ⟨of_decide_eq_true,decide_eq_true⟩
  simp [Edge.low,Edge.high,or_comm]

theorem image_degree (T : AtomRealization S) (x : Fin (S.free+S.fixed)) :
    count T.edges (fun e => backupTouches e (T.embedding.toFun x))=S.graph.degree x := by
  unfold count AtomRealization.edges Graph.degree
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply congrArg (fun f => S.graph.edges.filter f)
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,image_touches,decide_eq_true_eq]
  exact ⟨Or.imp (fun e => (T.embedding.injective e).symm)
    (fun e => (T.embedding.injective e).symm),
    Or.imp (fun e => congrArg T.embedding.toFun e.symm)
      (fun e => congrArg T.embedding.toFun e.symm)⟩

theorem line_split (x : Fin (S.free+S.fixed)) :
    (∃ t : Fin S.free,x=Fin.castAdd S.fixed t) ∨
    ∃ i : Fin S.fixed,x=Fin.natAdd S.free i := by
  by_cases h : x.val<S.free
  · exact .inl ⟨⟨_,h⟩,Fin.ext rfl⟩
  let i : Fin S.fixed := ⟨x.val-S.free,by omega⟩
  exact .inr ⟨i,Fin.ext (show x.val=S.free+(x.val-S.free) by omega)⟩

theorem outside_degree (T : AtomRealization S) (z : Fin v)
    (h : ∀ x,T.atFree x≠z) (b : ∀ i,S.anchor i≠z) :
    count T.edges (fun e => backupTouches e z)=0 := by
  unfold count
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro e m t
  have off (x) : T.embedding.toFun x ≠ z := by
    rcases line_split (S:=S) x with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact h i
    rw [T.attends];exact b i
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact ((image_touches T u z).mp t).elim (off _) (off _)

theorem free_not_fixed (T : AtomRealization S) (x : Fin S.free) (i : Fin S.fixed) :
    T.atFree x≠S.anchor i := by
  rw [←T.attends i]
  intro eq
  have e := congrArg Fin.val (T.embedding.injective eq)
  change x.val=S.free+i.val at e
  omega

end BHPT.AtomPrep.PinMerge
