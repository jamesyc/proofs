module
public import BHPT.AtomDecompLayout

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition
open Binary Nibble

variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)

noncomputable def prior := by
  classical exact (Leaf.occurrences F).filter (fun o => decide (D.Prior o))

theorem mem_prior {o} : o∈D.prior ↔ D.Prior o := by
  classical
  simp only [prior,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨m.1,m⟩⟩

theorem nd_prior : D.prior.Nodup := (Leaf.occurrences_unique F).filter _

namespace Installed
variable {D} (I : D.Installed v)

noncomputable def receipt (p : {o // o∈D.prior}) : AtomPriorReceipt I.layout :=
  let a := D.mem_prior.mp p.property
  let ne := fun e => p.val.2.low_ne_high (I.inj _ _ a.2.1 _ a.2.2 e)
  ⟨p.val,Edge.ofDistinct _ _ ne,I.old.mpr a.2.1,I.old.mpr a.2.2,Leaf.name_ofDistinct ne⟩

noncomputable def receipts := D.prior.attach.map I.receipt

theorem prior_paid {o} (h : D.Prior o) :
    ∃ p∈I.receipts,p.source=o :=
  ⟨I.receipt ⟨o,D.mem_prior.mpr h⟩,List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩,rfl⟩

theorem receipt_exact (p : {o // o∈D.prior}) :
    (I.receipt p).paid.val = name I.label p.val :=
  (I.receipt p).exactPair

theorem paid_distinct : (I.receipts.map AtomPriorReceipt.paid).Nodup := by
  unfold receipts
  rw [List.map_map]
  apply List.pairwise_map.mpr
  refine (Decomp.attach_nd D.nd_prior).imp ?_
  intro p q ne eq
  apply ne
  apply Subtype.ext
  exact I.exclusive _ (D.mem_prior.mp p.property) _ (D.mem_prior.mp q.property)
    ((I.receipt_exact p).symm.trans ((congrArg Subtype.val eq).trans (I.receipt_exact q)))

theorem paid_reserved : ∀ p∈I.receipts,∀ a,(I.templates a).edgeOK p.paid=false := by
  intro r m a
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  exact I.reserved _ (D.mem_prior.mp p.property) _ (I.receipt_exact p)

def Covered (o : Leaf.Occurrence F) : Prop :=
    ∃ a,∃ e∈(I.templates a).graph.edges,
      (⟨(I.templates a).guest,Edge.map (D.job a).2.embed e⟩ : Leaf.Occurrence F)=o

theorem covered_of {i} {A : OriginalAtom (F i) K} (m : A∈(D i).atoms) {f}
    (me : f∈A.graph.edges) : I.Covered ⟨i,Edge.map A.embed f⟩ := by
  obtain ⟨a,eq⟩ := List.mem_iff_get.mp (D.jobs_mem.mpr m)
  have aux : ∀ p : (u : Fin g) × OriginalAtom (F u) K,
      D.job a=p → ∀ e∈p.2.graph.edges,I.Covered ⟨p.1,Edge.map p.2.embed e⟩ := by
    intro p h e em
    subst p
    exact ⟨a,e,em,rfl⟩
  exact aux _ eq _ me

theorem covered {o : Leaf.Occurrence F} (m : o∈Leaf.occurrences F)
    (l : (I.layout.phase o.1 o.2.low).active=true)
    (h : (I.layout.phase o.1 o.2.high).active=true) :
    (∃ p∈I.receipts,p.source=o) ∨ I.Covered o := by
  obtain ⟨i,e⟩ := o
  have adj : (F i).graph.Adj e.low e.high :=
    ⟨e,Leaf.occurs_iff.mp m,.inl ⟨rfl,rfl⟩⟩
  have ll : e.low∉(D i).terminal := I.active_iff.mp l
  have hh : e.high∉(D i).terminal := I.active_iff.mp h
  by_cases lo : e.low∈(D i).anchors
  · by_cases hi : e.high∈(D i).anchors
    · exact .inl (I.prior_paid ⟨m,lo,hi⟩)
    obtain ⟨A,ma,x⟩ := ((I.valid i).freeCover _).mpr ⟨hi,hh⟩
    have rev := (F i).graph.adj_symm adj
    have y := (I.valid i).freeEdges _ ma _ x _ rev ll
    obtain ⟨j,k,u,w,a⟩ := A.lift_local x y rev
    obtain ⟨f,mf,eq⟩ := A.mapped_edge (e:=e) (A.graph.adj_symm a) w u
    exact .inr (eq ▸ I.covered_of ma mf)
  · obtain ⟨A,ma,x⟩ := ((I.valid i).freeCover _).mpr ⟨lo,ll⟩
    have y := (I.valid i).freeEdges _ ma _ x _ adj hh
    obtain ⟨j,k,u,w,a⟩ := A.lift_local x y adj
    obtain ⟨f,mf,eq⟩ := A.mapped_edge (e:=e) a u w
    exact .inr (eq ▸ I.covered_of ma mf)

/-- Native rejoin with real endpoints. Inactive vertices are the
chosen terminal tips; the source does not change across assignment. -/
noncomputable def payment : OrdinaryEdgeLayout I.layout where
  sourceEmbedding a := (D.job a).2.embed
  freeRole := by
    intro a t
    erw [(D.job a).2.free_at]
    exact I.at_free a t
  anchorRole := by
    intro a t
    erw [(D.job a).2.fixed_at]
    exact I.at_fixed a t
  anchorMatches := by
    intro a t
    erw [(D.job a).2.fixed_at]
    rfl
  prior := I.receipts
  oldDistinct := I.paid_distinct
  oldProtected := I.paid_reserved
  sourceCovered _ := I.covered
  terminalParent i x y a := (I.valid i).parentOnly x (I.terminal.mp a) y

theorem payments_real {a} {e} (h : e∈(I.templates a).graph.edges) :
    I.payment.source a e ∈ Leaf.occurrences F :=
  Leaf.occurs_iff.mpr ((D.job a).2.original h)

end Installed
end BHPT.AtomPrep.AtomDecomposition
