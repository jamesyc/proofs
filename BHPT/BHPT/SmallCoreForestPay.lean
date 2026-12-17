module
public import BHPT.SmallCoreForestChoices

@[expose] public section

/-! Translate a partial graph embedding into actual distinct physical
edges. An ownership predicate specifies which original live edges this
stage pays: a preplaced high-high edge need not be claimed again. -/
namespace BHPT.SmallCore

namespace PartialEmbedding
variable {v w : Nat} {G : Graph v} {H : Graph w} {live : List (Fin v)}

def ownedSource (G : Graph v) (live : List (Fin v)) (owner : Edge v → Bool) : List (Edge v) :=
  (G.induce live).edges.filter owner

@[simp] theorem mem_ownedSource {G : Graph v} {live : List (Fin v)} {owner : Edge v → Bool}
    {e : Edge v} : e∈ownedSource G live owner ↔
      e∈G.edges ∧ e.low∈live ∧ e.high∈live ∧ owner e=true := by
  simp only [ownedSource,List.mem_filter,Graph.mem_induce,and_assoc]

abbrev OwnedSource (G : Graph v) (live : List (Fin v)) (owner : Edge v → Bool) :=
  {e : Edge v // e∈ownedSource G live owner}

def transport (f : PartialEmbedding G H live) {owner : Edge v → Bool}
    (e : OwnedSource G live owner) : Edge w :=
  Edge.ofDistinct (f.image e.val.low) (f.image e.val.high)
    (fun h => e.val.low_ne_high
      (f.injectiveOn (mem_ownedSource.mp e.property).2.1
        (mem_ownedSource.mp e.property).2.2.1 h))

theorem transport_ends (f : PartialEmbedding G H live) {owner : Edge v → Bool}
    (e : OwnedSource G live owner) :
    ((f.transport e).low=f.image e.val.low ∧ (f.transport e).high=f.image e.val.high) ∨
      ((f.transport e).high=f.image e.val.low ∧ (f.transport e).low=f.image e.val.high) := by
  unfold transport Edge.ofDistinct
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem transport_injective (f : PartialEmbedding G H live) {owner : Edge v → Bool}
    {e g : OwnedSource G live owner} (eq : f.transport e=f.transport g) : e=g := by
  let a := mem_ownedSource.mp e.property
  let b := mem_ownedSource.mp g.property
  have low := congrArg Edge.low eq
  have high := congrArg Edge.high eq
  have straight (lo : f.image e.val.low=f.image g.val.low)
      (hi : f.image e.val.high=f.image g.val.high) : e=g := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (f.injectiveOn a.2.1 b.2.1 lo) (f.injectiveOn a.2.2.1 b.2.2.1 hi)
  have crossed (lo : f.image e.val.low=f.image g.val.high)
      (hi : f.image e.val.high=f.image g.val.low) : e=g := by
    have e1 := f.injectiveOn a.2.1 b.2.2.1 lo
    have e2 := f.injectiveOn a.2.2.1 b.2.1 hi
    have el : e.val.low.val<e.val.high.val := e.val.property
    have gl : g.val.low.val<g.val.high.val := g.val.property
    rw [e1,e2] at el
    omega
  rcases f.transport_ends e with ⟨e1,e2⟩ | ⟨e1,e2⟩ <;>
    rcases f.transport_ends g with ⟨g1,g2⟩ | ⟨g1,g2⟩
  · rw [e1,g1] at low; rw [e2,g2] at high
    exact straight low high
  · rw [e1,g2] at low; rw [e2,g1] at high
    exact crossed low high
  · rw [e2,g1] at low; rw [e1,g2] at high
    exact crossed high low
  · rw [e2,g2] at low; rw [e1,g1] at high
    exact straight high low

theorem transport_mem (f : PartialEmbedding G H live) {owner : Edge v → Bool}
    (e : OwnedSource G live owner) : f.transport e∈H.edges := by
  have src := mem_ownedSource.mp e.property
  have adj := f.adjacent src.2.1 src.2.2.1
    (show G.Adj e.val.low e.val.high from ⟨e.val,src.1,.inl ⟨rfl,rfl⟩⟩)
  exact Graph.mem_edge_of_adj (fun h => e.val.low_ne_high (f.injectiveOn src.2.1 src.2.2.1 h)) adj

def payment (f : PartialEmbedding G H live) (owner : Edge v → Bool) : List (Edge w) :=
  (ownedSource G live owner).attach.map f.transport

@[simp] theorem payment_length (f : PartialEmbedding G H live) (owner : Edge v → Bool) :
    (f.payment owner).length=(ownedSource G live owner).length := by simp [payment]

theorem payment_nodup (f : PartialEmbedding G H live) (owner : Edge v → Bool) :
    (f.payment owner).Nodup := by
  unfold payment
  have nd : (ownedSource G live owner).Nodup := (G.induce live).nodup.filter _
  have mapped : ((ownedSource G live owner).attach.map Subtype.val).Nodup := by
    rwa [List.attach_map_subtype_val]
  have src : (ownedSource G live owner).attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) mapped
  exact List.pairwise_map.mpr (src.imp (fun neq eq => neq (f.transport_injective eq)))

theorem payment_available (f : PartialEmbedding G H live) (owner : Edge v → Bool) :
    f.payment owner⊆H.edges := by
  intro e he
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
  exact f.transport_mem g

end PartialEmbedding

def debitForest (H : Graph w) (old : List (Edge w)) : Graph w :=
  ⟨H.edges.filter (fun e => !decide (e∈old)),H.nodup.filter _⟩

@[simp] theorem mem_debitForest {H : Graph w} {old : List (Edge w)} {e : Edge w} :
    e∈(debitForest H old).edges ↔ e∈H.edges ∧ e∉old := by
  simp [debitForest]

/-- The spent and unspent physical edges partition the original host
exactly once, provided the debits really were host edges. -/
theorem debitForest_length (H : Graph w) (old : List (Edge w))
    (nd : old.Nodup) (host : old⊆H.edges) :
    (debitForest H old).edges.length+old.length=H.edges.length := by
  have unique : ((debitForest H old).edges++old).Nodup :=
    List.nodup_append.mpr ⟨(debitForest H old).nodup,nd,by
      intro a ha b hb eq
      exact (mem_debitForest.mp ha).2 (eq.symm ▸ hb)⟩
  have p : ((debitForest H old).edges++old).Perm H.edges := by
    apply (List.perm_ext_iff_of_nodup unique H.nodup).2
    intro e
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact (mem_debitForest.mp h).1
      · exact host h
    · intro h
      by_cases before : e∈old
      · exact List.mem_append_right _ before
      · exact List.mem_append_left _ (mem_debitForest.mpr ⟨h,before⟩)
  simpa only [List.length_append] using p.length_eq

/-- Fixed-to-fixed edges can already be paid while still occurring in the
partial embedding. Only newly owned original edges need survive the
physical debit; testing all live edges would be too strong. -/
theorem pay_owned_after_debit {G : Graph v} {live : List (Fin v)} (H : Graph w)
    (old : List (Edge w)) (nd : old.Nodup) (f : PartialEmbedding G H live)
    (owner : Edge v → Bool)
    (ownedAvailable : ∀ e : PartialEmbedding.OwnedSource G live owner,
      (debitForest H old).Adj (f.image e.val.low) (f.image e.val.high)) :
    (old++f.payment owner).Nodup := by
  refine List.nodup_append.mpr ⟨nd,f.payment_nodup owner,?_⟩
  intro a ha b hb eq
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
  have he := PartialEmbedding.mem_ownedSource.mp e.property
  have edge := Graph.mem_edge_of_adj
    (fun h => e.val.low_ne_high (f.injectiveOn he.2.1 he.2.2.1 h)) (ownedAvailable e)
  have carried : f.transport e∈(debitForest H old).edges := edge
  exact (mem_debitForest.mp carried).2 (eq ▸ ha)

/-- Concrete sequential charges are edge-disjoint from all earlier
stages. This uses the *physical* debit graph, not a label-based proxy
for availability. -/
theorem pay_after_debit {G : Graph v} {live : List (Fin v)} (H : Graph w) (old : List (Edge w))
    (nd : old.Nodup) (f : PartialEmbedding G (debitForest H old) live)
    (owner : Edge v → Bool) : (old++f.payment owner).Nodup := by
  refine List.nodup_append.mpr ⟨nd,f.payment_nodup owner,?_⟩
  intro a ha b hb eq
  exact (mem_debitForest.mp (f.payment_available owner hb)).2 (eq ▸ ha)

end BHPT.SmallCore
