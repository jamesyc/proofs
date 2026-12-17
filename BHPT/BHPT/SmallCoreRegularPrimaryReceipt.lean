module
public import BHPT.SmallCoreRegularFringeComplete
public import BHPT.SmallCoreForestPay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

structure PlantedPrimary (x : Fin (m+1)) where
  owner : PrimaryOwner F n m x
  live : List (Fin (F owner.guest).order)
  placed : PartialEmbedding (F owner.guest).graph (Edge.graphComplete (m+1+p)) live
  rootLive : owner.root∈live
  rootAt : placed.image owner.root=activeHost p x
  tipsFree : ∀ u∈withheldLeaves (F owner.guest).graph owner.root,u∉live

structure PaidPrimary (x : Fin (m+1)) (A : PlantedPrimary (F:=F) (n:=n) (p:=p) x)
    (heads : List (Fin (m+1+p))) where
  tips : PrimaryTips A.owner heads
  after : PartialEmbedding (F A.owner.guest).graph (Edge.graphComplete (m+1+p))
    (A.live++heads.attach.map tips.tip)
  kept : ∀ u∈A.live,after.image u=A.placed.image u
  paid : ∀ y : {y // y∈heads},after.image (tips.tip y)=y.val

theorem graft_planted_primary (Q : binQuota n F m D) (x : Fin (m+1))
    (xu : x∈excluded F m D) (A : PlantedPrimary (F:=F) (n:=n) (p:=p) x)
    (K : List (Fin (m+1+p))) (kn : K.Nodup) (ks : K⊆Z.donorLabels) (thin : 30*β≤1)
    (locked : ∀ u∈A.live,A.placed.image u∈Z.fringeLabels→
      A.placed.image u=activeHost p x ∨ A.placed.image u∈K) :
    Nonempty (PaidPrimary x A (Z.paymentHeads Q x K)) := by
  obtain ⟨B⟩ := Z.pay_from_owner Q xu kn ks thin A.owner
  obtain ⟨N,stay,land⟩ := B.realize A.placed A.rootLive A.rootAt
    (fun y => A.tipsFree _ (B.pending y)) (by
      intro y ym
      have h := Z.payment_heads_valid Q xu ks y.property
      obtain ⟨u,um,e⟩ := List.mem_map.mp ym
      rcases locked u um (e.symm ▸ h.1) with q|q
      · exact h.2.1 (e.symm.trans q)
      · exact h.2.2 (e ▸ q))
    (fun y => Graph.adj_complete.mpr (Ne.symm (Z.payment_heads_valid Q xu ks y.property).2.1))
  exact ⟨⟨B,N,stay,land⟩⟩

namespace PaidPrimary
variable {x : Fin (m+1)} {A : PlantedPrimary (F:=F) (n:=n) (p:=p) x}
  {heads : List (Fin (m+1+p))} (P : PaidPrimary x A heads)

theorem physical_name (y : {y // y∈heads}) :
    Orientation.name (P.after.image A.owner.root,P.after.image (P.tips.tip y))=
      Orientation.name (activeHost p x,y.val) := by rw [P.kept _ A.rootLive,A.rootAt,P.paid]

theorem real_original_edge (y : {y // y∈heads}) :
    P.tips.originalOccurrence y∈Leaf.occurrences F ∧
    (F A.owner.guest).graph.Adj A.owner.root (P.tips.tip y) :=
  ⟨P.tips.original_occurrence_mem y,(P.tips.tip_leaf y).2⟩

end PaidPrimary

/-- Each exact primary fringe request has a leaf in the original
paying guest, with a genuine extension of that guest's planted core.
This leaves no mismatch between host-census entries and executable
guest embeddings at the primary rejoin. -/
theorem primary_graft_all (Q : binQuota n F m D) (K : Fin (m+1)→List (Fin (m+1+p)))
    (kn : ∀ x,(K x).Nodup) (ks : ∀ x,K x⊆Z.donorLabels) (thin : 30*β≤1)
    (seed : (x : {x // x∈excluded F m D}) → PlantedPrimary (F:=F) (n:=n) (p:=p) x.val)
    (locked : ∀ x u,u∈(seed x).live→(seed x).placed.image u∈Z.fringeLabels→
      (seed x).placed.image u=activeHost p x.val ∨ (seed x).placed.image u∈K x.val) :
    ∃ finish : (x : {x // x∈excluded F m D}) →
        PaidPrimary x.val (seed x) (Z.paymentHeads Q x.val (K x.val)),
      ∀ e∈Z.primaryFringeEdges Q K,∃ (x : {x // x∈excluded F m D}),
        ∃ y : {y // y∈Z.paymentHeads Q x.val (K x.val)},
        (finish x).tips.originalOccurrence y∈Leaf.occurrences F ∧
        Orientation.name ((finish x).after.image (seed x).owner.root,
          (finish x).after.image ((finish x).tips.tip y))=e.val := by
  classical
  let finish (x : {x // x∈excluded F m D}) := Classical.choice
    (Z.graft_planted_primary Q x.val x.property (seed x) (K x.val) (kn _) (ks _) thin (locked x))
  refine ⟨finish,?_⟩
  intro e em
  obtain ⟨x,xu,y,ym,eq⟩ := (Z.mem_primaryFringeEdges Q K e).mp em
  exact ⟨⟨x,xu⟩,⟨y,ym⟩,(finish ⟨x,xu⟩).tips.original_occurrence_mem _,
    ((finish ⟨x,xu⟩).physical_name _).trans eq.symm⟩

end BHPT.SmallCore.Regular.Layout
