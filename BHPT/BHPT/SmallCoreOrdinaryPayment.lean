module
public import BHPT.SmallCoreOrdinaryDebit
public import BHPT.SmallCorePartialColoring
public import BHPT.AtomDecompCount

@[expose] public section

/-! Transfer an installed ordinary row back to the physical debit ledger.
Only original owned occurrences are paid; earlier seed payments are
not charged twice. All touched row-zone labels inherit their actual
original low-degree source bound. -/
namespace BHPT.SmallCore
open SlotJoin AtomPrep.Decomp

namespace PartialEmbedding
variable {G : Graph v} {H : Graph w} {live : List (Fin v)}

def paymentGraph (f : PartialEmbedding G H live) (own : Edge v→Bool) : Graph w :=
  ⟨f.payment own,f.payment_nodup own⟩

theorem endpoint_of_transport (f : PartialEmbedding G H live) {owner : Edge v→Bool}
    (e : OwnedSource G live owner) {y : Fin w} (ha : endpoint (f.transport e) y) :
    ∃ x,endpoint e.val x ∧ x∈live ∧ f.image x=y := by
  obtain ⟨_,lo,hi,_⟩ := mem_ownedSource.mp e.property
  rcases f.transport_ends e with ⟨l,h⟩ | ⟨h,l⟩
  · rcases ha with he | he
    · exact ⟨e.val.low,.inl rfl,lo,l.symm.trans he.symm⟩
    · exact ⟨e.val.high,.inr rfl,hi,h.symm.trans he.symm⟩
  · rcases ha with he | he
    · exact ⟨e.val.high,.inr rfl,hi,l.symm.trans he.symm⟩
    · exact ⟨e.val.low,.inl rfl,lo,h.symm.trans he.symm⟩

theorem transport_at (f : PartialEmbedding G H live) {owner : Edge v→Bool}
    (e : OwnedSource G live owner) {x : Fin v} (liveX : x∈live)
    (ha : endpoint (f.transport e) (f.image x)) : endpoint e.val x := by
  obtain ⟨y,hy,liveY,eq⟩ := f.endpoint_of_transport e ha
  have expected := f.injectiveOn liveY liveX eq
  exact expected ▸ hy

theorem payment_degree (f : PartialEmbedding G H live) (own : Edge v→Bool)
    {x : Fin v} (hx : x∈live) : (f.paymentGraph own).degree (f.image x)≤G.degree x := by
  let L := (f.payment own).filter (Graph.incident (f.image x))
  change L.length≤(G.edges.filter (Graph.incident x)).length
  refine inject_bound ((f.payment_nodup own).filter _) _ (fun e u =>
    ∃ g : OwnedSource G live own,g.val=u ∧ f.transport g=e) ?_ ?_
  · intro e he
    obtain ⟨h,contact⟩ := List.mem_filter.mp he
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
    have ep : endpoint g.val x := f.transport_at g hx (by simpa [Graph.incident,endpoint] using contact)
    refine ⟨g.val,List.mem_filter.mpr ⟨(mem_ownedSource.mp g.property).1,?_⟩,g,rfl,rfl⟩
    simpa [Graph.incident,endpoint] using ep
  · rintro a _ b _ u _ ⟨g,gu,ga⟩ ⟨h,hu,hb⟩
    have eq : g=h := Subtype.ext (gu.trans hu.symm)
    exact ga.symm.trans (eq ▸ hb)

theorem payment_degree_off (f : PartialEmbedding G H live) (own : Edge v→Bool)
    {y : Fin w} (off : ∀ x∈live,f.image x≠y) : (f.paymentGraph own).degree y=0 := by
  unfold paymentGraph Graph.degree
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨h,contact⟩ := List.mem_filter.mp he
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,_,hx,eq⟩ := f.endpoint_of_transport g (by simpa [Graph.incident,endpoint] using contact)
  exact off _ hx eq

end PartialEmbedding

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)
variable {H : Graph w} {f : PartialEmbedding G.graph H S.outside} {R : List (Edge w)}
    (J : S.Installed f R)

/-- An original slot endpoint occupies an endpoint of its assigned
physical row; the conclusion follows from the installed payment
certificate, independent of the internal Hall-selection implementation. -/
theorem Installed.slot_image {x : Fin G.order} (hx : x∈vertices S.slots) :
    J.full.image x∈vertices R := by
  obtain ⟨e,he,ep⟩ := mem_vertices.mp hx
  have old := (slot_edges_orig G S.induced he).1
  have lx : e.low∈S.outside++vertices S.slots := S.fills _
  have hx : e.high∈S.outside++vertices S.slots := S.fills _
  let p : PartialEmbedding.OwnedSource G.graph (S.outside++vertices S.slots)
      (fun e => decide (e∈S.slots)) :=
    ⟨e,PartialEmbedding.mem_ownedSource.mpr ⟨old,lx,hx,decide_eq_true he⟩⟩
  have pay : J.full.transport p∈J.full.payment (fun e => decide (e∈S.slots)) :=
    List.mem_map.mpr ⟨p,by simp,rfl⟩
  have hit : endpoint (J.full.transport p) (J.full.image x) := by
    rcases J.full.transport_ends p with ⟨l,h⟩ | ⟨l,h⟩ <;>
      rcases ep with rfl | rfl
    · exact .inl l.symm
    · exact .inr h.symm
    · exact .inr l.symm
    · exact .inl h.symm
  exact mem_vertices.mpr ⟨_,J.rowPaid.mem_iff.mp pay,hit⟩

theorem slot_degree {x : Fin G.order} (hx : x∈vertices S.slots) : G.graph.degree x≤K := by
  obtain ⟨e,he,xl|xh⟩ := mem_vertices.mp hx
  · exact xl.symm ▸ (slot_edges_orig G S.induced he).2.1
  · exact xh.symm ▸ (slot_edges_orig G S.induced he).2.2

theorem edge_among_slots {e : Edge G.order} (em : e∈G.graph.edges)
    (lo : e.low∈vertices S.slots) (hi : e.high∈vertices S.slots) : e∈S.slots := by
  obtain ⟨g,hg,lg⟩ := mem_vertices.mp lo
  obtain ⟨h,hh,rh⟩ := mem_vertices.mp hi
  have same : g=h := by
    apply Classical.byContradiction
    intro ne
    exact original_distinct_slot_nonadjacent S.induced hg hh ne lg rh
      (show G.graph.Adj e.low e.high from ⟨e,em,.inl ⟨rfl,rfl⟩⟩)
  have rh' : endpoint g e.high := same.symm ▸ rh
  have tg := Coloring.all_ends lg rh'
  have te := Coloring.all_ends (show endpoint e e.low from .inl rfl)
    (show endpoint e e.high from .inr rfl)
  have eq := Coloring.tip_inj lg (.inl rfl)
    ((tg.resolve_left e.low_ne_high.symm).symm.trans (te.resolve_left e.low_ne_high.symm))
  exact eq ▸ hg

/-- Every newly paid edge fully inside the row zone belongs to this
exact row; all crossing edges are billed elsewhere, never to a later
matching row. -/
theorem Installed.internal_zone {zone : List (Fin w)}
    (oldOff : ∀ x∈S.outside,f.image x∉zone) (own : Edge G.order→Bool) {a : Edge w}
    (ap : a∈J.full.payment own) (lo : a.low∈zone) (hi : a.high∈zone) : a∈R := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ap
  have hs : e.val.low∈vertices S.slots ∧ e.val.high∈vertices S.slots := by
    have caps : J.full.image e.val.low∈zone ∧ J.full.image e.val.high∈zone := by
      rcases J.full.transport_ends e with ⟨x,y⟩ | ⟨x,y⟩
      · exact ⟨x ▸ lo,y ▸ hi⟩
      · exact ⟨x ▸ hi,y ▸ lo⟩
    have enter (x : Fin G.order) (hx : J.full.image x∈zone) : x∈vertices S.slots := by
      rcases List.mem_append.mp (S.fills x) with h | h
      · exact False.elim (oldOff x h (J.retained x h ▸ hx))
      · exact h
    exact ⟨enter _ caps.1,enter _ caps.2⟩
  have slot := S.edge_among_slots (PartialEmbedding.mem_ownedSource.mp e.property).1 hs.1 hs.2
  let s : PartialEmbedding.OwnedSource G.graph (S.outside++vertices S.slots) (fun e => decide (e∈S.slots)) :=
    ⟨e.val,PartialEmbedding.mem_ownedSource.mpr ⟨(slot_edges_orig G S.induced slot).1,
      S.fills _,S.fills _,decide_eq_true slot⟩⟩
  have eq : J.full.transport e=J.full.transport s := rfl
  rw [eq]
  exact J.rowPaid.mem_iff.mp (List.mem_map.mpr ⟨s,by simp,rfl⟩)

/-- Current ordinary payments add at most K incidences at any row-zone
label, and add zero there if the assigned physical row is empty. -/
theorem Installed.zone_charge {zone : List (Fin w)}
    (oldOff : ∀ x∈S.outside,f.image x∉zone) (own : Edge G.order→Bool) (y : Fin w) (hy : y∈zone) :
    (J.full.paymentGraph own).degree y≤K*(if r=0 then 0 else 1) := by
  by_cases hit : ∃ x,J.full.image x=y
  · obtain ⟨x,rfl⟩ := hit
    have hs : x∈vertices S.slots := by
      rcases List.mem_append.mp (S.fills x) with old | new
      · exact False.elim (oldOff x old (J.retained x old ▸ hy))
      · exact new
    have nz : r≠0 := by
      intro z
      have es : S.slots=[] := List.eq_nil_of_length_eq_zero (S.size.trans z)
      simp [SlotJoin.vertices,es] at hs
    rw [ite_eq_right nz,Nat.mul_one]
    exact Nat.le_trans (J.full.payment_degree own (S.fills x)) (S.slot_degree hs)
  · have zero := J.full.payment_degree_off own (fun x _ hx => hit ⟨x,hx⟩)
    rw [zero]
    exact Nat.zero_le _

end OrdinarySlots
end BHPT.SmallCore
