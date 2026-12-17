module
public import BHPT.TerminalDegreeSpend
public import BHPT.AtomDecompPayment
public import BHPT.AtomBulkFinishSites

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Installed
open Binary Nibble PinMerge
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
variable (I : D.Installed v) (P : PaidOrdinaryAtoms I.templates)

theorem prior_spent {r : AtomPriorReceipt I.layout} (m : r∈I.receipts) :
    r.paid∈(Leaf.spentGraph (I.layout.frame P)).edges := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  let r := I.receipt p
  have source : r.source∈Leaf.occurrences F := (D.mem_prior.mp p.property).1
  have internal : Leaf.internal (I.layout.frame P) r.source=true := by
    change (I.layout.phase r.source.1 r.source.2.low).active &&
      (I.layout.phase r.source.1 r.source.2.high).active=true
    rw [r.oldLow,r.oldHigh]
    rfl
  unfold Leaf.spentGraph
  exact List.mem_filter.mpr ⟨Edge.mem_complete _,decide_eq_true
    (List.mem_map.mpr ⟨r.source,List.mem_filter.mpr ⟨source,internal⟩,r.paid_name P⟩)⟩

theorem atom_spent {f : Edge v} (m : f∈P.choices.flatMap AtomChoice.edges) :
    f∈(Leaf.spentGraph (I.layout.frame P)).edges := by
  obtain ⟨⟨a,t⟩,mt,h⟩ := List.mem_flatMap.mp m
  have z : f∈t.edges := h
  rw [P.pick_eq a t mt] at z
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp z
  let E := I.payment
  let o := E.source a e
  have cover := I.payments_real me
  have active (x : Fin ((I.templates a).free+(I.templates a).fixed)) :
      (I.layout.phase (I.templates a).guest ((E.sourceEmbedding a).toFun x)).active=true := by
    refine Fin.addCases ?_ ?_ x
    · intro y
      rw [E.freeRole]
      rfl
    · intro y
      rw [E.anchorRole]
      rfl
  have l : (I.layout.phase o.1 o.2.low).active=true := by
    change (I.layout.phase (I.templates a).guest (Edge.map (E.sourceEmbedding a) e).low).active=true
    unfold Edge.map Edge.ofDistinct
    split
    · exact active e.low
    · exact active e.high
  have u : (I.layout.phase o.1 o.2.high).active=true := by
    change (I.layout.phase (I.templates a).guest (Edge.map (E.sourceEmbedding a) e).high).active=true
    unfold Edge.map Edge.ofDistinct
    split
    · exact active e.high
    · exact active e.low
  have internal : Leaf.internal (I.layout.frame P) o=true := Bool.and_eq_true_iff.mpr ⟨l,u⟩
  unfold Leaf.spentGraph
  exact List.mem_filter.mpr ⟨Edge.mem_complete _,decide_eq_true
    (List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨cover,internal⟩,E.paid_name P a e⟩)⟩

theorem paid_incidence_separated (L : List (Edge v))
    (nodup : L.Nodup) (prior : ∀ e∈L,∃ p∈I.receipts,p.paid=e) (y : Fin v) :
    count L (fun e=>backupTouches e y)+
        count (P.choices.flatMap AtomChoice.edges) (fun e=>backupTouches e y)≤
      (Leaf.spentGraph (I.layout.frame P)).degree y := by
  let A := P.choices.flatMap AtomChoice.edges
  let touch (e : Edge v) := backupTouches e y
  have no (e) (m : e∈L) : e∉A := by
    obtain ⟨p,mp,eq⟩ := prior e m
    intro a
    obtain ⟨t,_,x⟩ := List.mem_flatMap.mp a
    obtain ⟨f,mf,rel⟩ := List.mem_map.mp x
    have no := I.paid_reserved p mp t.1
    rw [eq,←rel,t.2.edgesAllowed f mf] at no
    cases no
  have uniq : (L++A).Nodup := List.nodup_append.mpr
    ⟨nodup,P.edgesDistinct,fun e h f q eq=>no e h (eq.symm ▸ q)⟩
  have cap := List.Nodup.length_le_of_subset (uniq.filter touch)
    (l₂:=((Leaf.spentGraph (I.layout.frame P)).edges.filter touch)) (by
      intro e h
      obtain ⟨h,t⟩ := List.mem_filter.mp h
      apply List.mem_filter.mpr
      refine ⟨?_,t⟩
      rcases List.mem_append.mp h with a|b
      · obtain ⟨p,mp,eq⟩ := prior e a
        exact eq ▸ I.prior_spent P mp
      · exact I.atom_spent P b)
  have target : ((Leaf.spentGraph (I.layout.frame P)).edges.filter touch).length=
      (Leaf.spentGraph (I.layout.frame P)).degree y := by
    unfold Graph.degree
    apply congrArg List.length
    apply congrArg ((Leaf.spentGraph (I.layout.frame P)).edges.filter ·)
    funext e
    have x : (e.low=y ∨ e.high=y) ↔ (y=e.low ∨ y=e.high) :=
      ⟨fun p=>p.imp Eq.symm Eq.symm,fun p=>p.imp Eq.symm Eq.symm⟩
    unfold touch backupTouches
    by_cases k : e.low=y ∨ e.high=y
    · rw [decide_eq_true k,decide_eq_true (x.mp k)]
    · rw [decide_eq_false k,decide_eq_false (fun q=>k (x.mpr q))]
  rw [target,List.filter_append,List.length_append] at cap
  exact cap

end BHPT.AtomPrep.AtomDecomposition.Installed
