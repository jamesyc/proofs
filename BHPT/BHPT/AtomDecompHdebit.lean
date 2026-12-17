module
public import BHPT.AtomDecompHcount

@[expose] public section

/-! Counting the actual graph residual rather than merely setting a
target parameter. The residual is the complement of paid exterior
edges on the same host. B's bijective bills debit exactly the tips. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase

variable {n g c K w l j u d p : Nat} {F : Family g}
    {P : (i : Fin g)→BarePacking (F i)} (C : Plans P)

def postponed : List (Leaf.Occurrence F) :=
  (List.finRange g).flatMap fun i => (C i).removed.map (Sigma.mk i)

theorem mem_postponed (o : Leaf.Occurrence F) :
    o∈postponed C ↔ o.2∈(C o.1).removed := by
  cases o with
  | mk i x =>
    constructor
    · intro m
      obtain ⟨k,_,e⟩ := List.mem_flatMap.mp m
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp e
      cases eq
      exact hy
    · intro m
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,m,rfl⟩⟩

theorem postponement :
    (exteriorOccurrences C ++ postponed C).Perm (Leaf.occurrences F) := by
  have distinct : (postponed C).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro i _
      exact List.Pairwise.map (Sigma.mk i) (fun _ _ e v => by cases v; exact e rfl)
        (C i).removed_distinct
    · exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
        exact ne (congrArg Sigma.fst eq))
  have dis : (exteriorOccurrences C ++ postponed C).Nodup := List.nodup_append.mpr
    ⟨(Leaf.occurrences_unique F).filter _,distinct,fun x a y b e =>
      (of_decide_eq_true (List.mem_filter.mp a).2) ((mem_postponed C x).mp (e.symm ▸ b))⟩
  apply (List.perm_ext_iff_of_nodup dis (Leaf.occurrences_unique F)).mpr
  intro o
  rw [List.mem_append,mem_postponed]
  constructor
  · exact fun m => m.elim (fun a => (List.mem_filter.mp a).1)
      (fun b => Leaf.occurs_iff.mpr ((C o.1).removed_sub b))
  · intro m
    by_cases h : o.2∈(C o.1).removed
    · exact .inr h
    · exact .inl (List.mem_filter.mpr ⟨m,decide_eq_true h⟩)

theorem debit_identity :
    (exteriorOccurrences C).length + debit C = totalEdges F := by
  have e := (postponement C).length_eq
  rw [List.length_append] at e
  simpa only [debit,totalEdges,postponed,Leaf.occurrences,List.length_flatMap,
    List.length_map,List.finRange,List.map_ofFn,Function.comp_def,Series,Tree.size] using e

def hostRows (L : List (Edge (hostOrder n))) := L.map Subtype.val

theorem rows_unique {L : List (Edge (hostOrder n))} (d : L.Nodup) :
    (hostRows (n:=n) L).Nodup := List.pairwise_map.mpr (d.imp fun ne e => ne (Subtype.ext e))

theorem exact_complement (A : Exterior C n)
    (all : ∀ e,e∈A.residual.edges ↔
       ∀ o∈exteriorOccurrences C,e.val≠exteriorName A.image o) :
    A.residual.edges.length+(exteriorOccurrences C).length=hostBudget n := by
  let U := hostRows (n:=n) A.residual.edges
  let V := (exteriorOccurrences C).map (exteriorName A.image)
  let H := hostRows (n:=n) (Edge.complete (hostOrder n))
  have d : (U++V).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨rows_unique A.residual.nodup,A.originalEdgesDistinct,?_⟩
    intro x hx y hy e
    obtain ⟨o,m,rfl⟩ := List.mem_map.mp hy
    exact A.unused _ m (e ▸ hx)
  have p : (U++V).Perm H := by
    apply (List.perm_ext_iff_of_nodup d (rows_unique (Edge.complete_nodup _))).mpr
    intro z
    rw [List.mem_append]
    constructor
    · rintro (a|b)
      · obtain ⟨f,_,rfl⟩ := List.mem_map.mp a
        exact List.mem_map.mpr ⟨f,Edge.mem_complete _,rfl⟩
      · obtain ⟨o,m,rfl⟩ := List.mem_map.mp b
        have x := List.mem_filter.mp m
        have out : o.2∉(C o.1).removed := of_decide_eq_true x.2
        have h := ((C o.1).mem_keptGraph _).mp
          (List.mem_filter.mpr ⟨Leaf.occurs_iff.mp x.1,decide_eq_true out⟩)
        have ne := fun e => o.2.low_ne_high (A.injective o.1 _ _ h.2.1 h.2.2 e)
        exact List.mem_map.mpr ⟨Edge.ofDistinct _ _ ne,Edge.mem_complete _,Leaf.name_ofDistinct ne⟩
    · intro h
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      by_cases b : e.val∈V
      · exact .inr b
      · exact .inl (List.mem_map.mpr ⟨e,(all _).mpr (fun o m v =>
          b (List.mem_map.mpr ⟨o,m,v.symm⟩)),rfl⟩)
  simpa only [U,V,H,hostRows,List.length_append,List.length_map,exactHostBudget]
    using p.length_eq

namespace Program
variable {W : Batch F} {B : (i : Fin g)→BarePacking (W.family i)}
    (S : Program W K w l (hostOrder n)) (C : Plans B)
    (high : 2≤baseCut w K (hostOrder n)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder n))
    (Q : PaidOrdinaryAtoms ((S.trim C high ok).templates I))

theorem before_parity (s : NormalStock n F) :
    (S.exterior C high ok I Q).residual.edges.length=debit C+W.ids.length := by
  have a := exact_complement C _ (S.complement C high ok I Q)
  have b := debit_identity C
  have e := W.budget.trans s.full
  omega

theorem after_parity (s : NormalStock n F)
    (V : W.Ports (S.exterior C high ok I Q))
    {pending : List (Fin (hostOrder n) × Fin (hostOrder n))}
    (R : LeafRoster.BReceipt (L:=W.roster (S.exterior C high ok I Q) V)
      (H:=(S.exterior C high ok I Q).residual) pending p d) :
    R.residual.edges.length=debit C := by
  have e : R.residual.edges.length + W.ids.length =
      (S.exterior C high ok I Q).residual.edges.length := R.length
  rw [S.before_parity C high ok I Q s] at e
  exact Nat.add_right_cancel e

end Program
end BHPT.AtomPrep.Parity
