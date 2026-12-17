module
public import BHPT.SmallCorePrimaryForestProvenance
public import BHPT.SmallCoreOrdinaryPayment

@[expose] public section

/-! Lasting fixed high/pivot images are a geometric seed, not a
permission to repay old edges. Only new low-owned edges are read
from the physical residual, even though fixed adjacency is present
in the overlay used to extend partial embeddings. -/
namespace BHPT.SmallCore

noncomputable def seedOverlay (H : Graph w) (S : List (Edge w)) : Graph w :=
  ⟨(Edge.complete w).filter (fun e => decide (e∈H.edges ∨ e∈S)),(Edge.complete_nodup _).filter _⟩

theorem mem_seed_overlay {H : Graph w} {S : List (Edge w)} {e : Edge w} :
    e∈(seedOverlay H S).edges↔e∈H.edges∨e∈S := by
  simp only [seedOverlay,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Edge.mem_complete _,h⟩⟩

theorem overlay_contains {H : Graph w} {S : List (Edge w)} {x y : Fin w}
    (h : H.Adj x y) : (seedOverlay H S).Adj x y := by
  obtain ⟨e,em,h⟩ := h
  exact ⟨e,mem_seed_overlay.mpr (.inl em),h⟩

namespace PartialEmbedding
variable {G : Graph v} {H : Graph w} {fixed low : List (Fin v)}

abbrev seedEdges (s : PartialEmbedding G H fixed) := s.payment (fun _ => true)

theorem seedEdges_adj (s : PartialEmbedding G H fixed)
    {x y : Fin v} (hx : x∈fixed) (hy : y∈fixed) (edge : G.Adj x y) :
    (seedOverlay B s.seedEdges).Adj (s.image x) (s.image y) := by
  obtain ⟨d,m,a|a⟩ := edge
  · let l : OwnedSource G fixed (fun _ => true) :=
      ⟨d,mem_ownedSource.mpr ⟨m,a.1 ▸ hx,a.2 ▸ hy,rfl⟩⟩
    have em : s.transport l∈s.seedEdges := List.mem_map.mpr ⟨l,List.mem_attach _ _,rfl⟩
    have ep := s.transport_ends l
    change _ at ep
    refine ⟨_,mem_seed_overlay.mpr (.inr em),?_⟩
    rcases ep with r|r
    · exact .inl ⟨(congrArg s.image a.1).trans r.1.symm,(congrArg s.image a.2).trans r.2.symm⟩
    · exact .inr ⟨(congrArg s.image a.1).trans r.1.symm,(congrArg s.image a.2).trans r.2.symm⟩
  · let l : OwnedSource G fixed (fun _ => true) :=
      ⟨d,mem_ownedSource.mpr ⟨m,a.2 ▸ hy,a.1 ▸ hx,rfl⟩⟩
    have em : s.transport l∈s.seedEdges := List.mem_map.mpr ⟨l,List.mem_attach _ _,rfl⟩
    have ep := s.transport_ends l
    refine ⟨_,mem_seed_overlay.mpr (.inr em),?_⟩
    rcases ep with r|r
    · exact .inr ⟨(congrArg s.image a.1).trans r.2.symm,(congrArg s.image a.2).trans r.1.symm⟩
    · exact .inl ⟨(congrArg s.image a.1).trans r.2.symm,(congrArg s.image a.2).trans r.1.symm⟩

def inSeedOverlay (s : PartialEmbedding G H fixed) (B : Graph w) :
    PartialEmbedding G (seedOverlay B s.seedEdges) fixed where
  image := s.image
  injectiveOn := s.injectiveOn
  adjacent := fun hx hy xy => s.seedEdges_adj hx hy xy

theorem seedEnds (s : PartialEmbedding G H fixed) {R : List (Fin w)}
    (out : ∀ x∈fixed,s.image x∉R) {e : Edge w} (em : e∈s.seedEdges) :
    e.low∉R ∧ e.high∉R := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp em
  have h := mem_ownedSource.mp a.property
  rcases s.transport_ends a with x|x
  · exact ⟨x.1.symm ▸ out _ h.2.1,x.2.symm ▸ out _ h.2.2.1⟩
  · exact ⟨x.2.symm ▸ out _ h.2.2.1,x.1.symm ▸ out _ h.2.1⟩

theorem low_spent_in_base {S : List (Edge w)} {R : List (Fin w)}
    (f : PartialEmbedding G (seedOverlay H S) (low++fixed))
    (lowIn : ∀ x∈low,f.image x∈R)
    (outside : ∀ e∈S,e.low∉R ∧ e.high∉R) :
    f.lowPayment⊆H.edges := by
  intro e em
  rcases (mem_seed_overlay.mp (f.payment_available _ em)) with available|seed
  · exact available
  · exact False.elim ((f.low_payment_touches lowIn em).elim (outside e seed).1 (outside e seed).2)

theorem low_batch_degree (f : PartialEmbedding G H (low++fixed))
    {R : List (Fin w)} (d : Nat) (small : ∀ x∈low,G.degree x≤d)
    (outside : ∀ x∈fixed,f.image x∉R) (y : Fin w) (yr : y∈R) :
    (f.paymentGraph (lowOwner low)).degree y≤
      (if y∈low.map f.image then d else 0) := by
  by_cases happened : y∈low.map f.image
  · rw [ite_eq_left happened]
    obtain ⟨x,xm,eq⟩ := List.mem_map.mp happened
    exact eq ▸ Nat.le_trans (f.payment_degree _ (List.mem_append_left _ xm)) (small _ xm)
  · rw [ite_eq_right happened]
    have z := f.payment_degree_off (lowOwner low) (y:=y) (by
      intro x xm eq
      rcases List.mem_append.mp xm with a|a
      · exact happened (List.mem_map.mpr ⟨x,a,eq⟩)
      · exact outside x a (eq.symm ▸ yr))
    omega

end PartialEmbedding

theorem forest_charge_batch (G : Graph v) (start : List (Fin w×Nat)) (low : List (Fin v))
    (f : Fin v→Fin w) (threshold headroom : Nat)
    (once : (low.map f).Nodup) (old : ∀ y,forestLoad start y≤threshold+headroom)
    (fresh : ∀ x∈low,f x∉busyForest start threshold)
    (degree : ∀ x∈low,G.degree x≤headroom) :
    ∀ y,forestLoad (forestCharges G low f++start) y≤threshold+headroom := by
  induction low with
  | nil => exact old
  | cons x L ih =>
    have m : x∈x::L := List.mem_cons_self
    have tail := ih (List.nodup_cons.mp once).2 (fun u um => fresh u (List.mem_cons_of_mem _ um))
      (fun u um => degree u (List.mem_cons_of_mem _ um))
    have notUsed : f x∉L.map f := (List.nodup_cons.mp once).1
    have traceEq : forestLoad (forestCharges G L f++start) (f x)=forestLoad start (f x) := by
      unfold forestLoad
      have a : (mass (forestCharges G L f++start) (fun row => if row.1=f x then row.2 else 0))=
          mass (forestCharges G L f) (fun row => if row.1=f x then row.2 else 0)+
          mass start (fun row => if row.1=f x then row.2 else 0) := by simp only [mass,List.map_append,List.sum_append]
      rw [a]
      have z : mass (forestCharges G L f) (fun row => if row.1=f x then row.2 else 0)=0 := by
        unfold mass forestCharges
        rw [List.map_map]
        have all : List.map ((fun row : Fin w×Nat => if row.1=f x then row.2 else 0) ∘
            (fun t => (f t,G.degree t))) L=List.map (fun _ => 0) L := by
          apply List.map_congr_left
          intro t tm
          have nt : f t≠f x := fun eq => notUsed (List.mem_map.mpr ⟨t,tm,eq⟩)
          simp [nt]
        rw [all]
        change mass L (fun _ => 0)=0
        rw [mass_const,Nat.zero_mul]
      rw [z,Nat.zero_add]
    have newFresh : f x∉busyForest (forestCharges G L f++start) threshold := by
      intro h
      have cut : threshold≤forestLoad (forestCharges G L f++start) (f x) :=
        of_decide_eq_true (List.mem_filter.mp h).2
      rw [traceEq] at cut
      exact fresh x m (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true cut⟩)
    exact forestLoad_insert _ _ _ _ _ tail newFresh (degree x m)

end BHPT.SmallCore
