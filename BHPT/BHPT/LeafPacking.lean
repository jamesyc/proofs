module
public import BHPT.LeafEdges

@[expose] public section

namespace BHPT.Leaf

open Binary
variable {m n : Nat} {F : Family m}
local notation "w" => hostOrder n

theorem map_occurrences (f : (i : Fin m) → Edge.Embedding (F i).order w) :
    (occurrences F).map (fun o => Edge.map (f o.1) o.2) = paidEdges F f := by
  unfold occurrences paidEdges
  rw [List.map_flatMap]
  simp [List.flatMap,List.map_map,List.finRange,Function.comp_def]

/-- Attaching the prepared leaf slots closes the actual graph packing, including
vertex injectivity and edge disjointness across the retained and residual parts.
The leaf-removal and residual conditions are local inputs, not axioms. -/
theorem finish_packing (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) (leafEdges : LeafEdges P)
    (oldDistinct : (oldNames P).Nodup) (restDistinct : (A.map Orientation.name).Nodup)
    (disjoint : ∀ e∈oldNames P, e ∉ A.map Orientation.name) :
    Nonempty (Packing n F) := by
  let f := embeddings P B ok
  let get := finalEdge P B ok
  have real : (occurrences F).map get = paidEdges F f := map_occurrences f
  have ticketPhysical : (B.tickets.map (fun t => Orientation.name t.edge)).Nodup := by
    have h := (B.arcs.map Orientation.name).symm.nodup restDistinct
    simpa [List.map_map,Function.comp_def] using h
  have toRest {t : Ticket w m} (ht : t∈B.tickets) : Orientation.name t.edge ∈ A.map Orientation.name :=
    List.mem_map.mpr ⟨t.edge,B.arcs.subset (List.mem_map.mpr ⟨t,ht,rfl⟩),rfl⟩
  have toOld {o : Occurrence F} (hm : o∈occurrences F) (hi : internal P o=true) :
      oldName P o∈oldNames P :=
    List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨hm,hi⟩,rfl⟩
  have inj : ∀ {a b}, a∈occurrences F → b∈occurrences F → get a=get b → a=b := by
    intro a b ha hb eq
    have e : (get a).val=(get b).val := congrArg Subtype.val eq
    cases pa : internal P a <;> cases pb : internal P b
    · obtain ⟨s,hs,sg,sa⟩ := terminal_final P B ok leafEdges ha pa
      obtain ⟨t,ht,tg,tb⟩ := terminal_final P B ok leafEdges hb pb
      have same := eq_of_nodup_key B.tickets (fun t => Orientation.name t.edge) ticketPhysical
        hs ht (sa.symm.trans (e.trans tb))
      have index : a.1=b.1 := sg.symm.trans ((congrArg Ticket.guest same).trans tg)
      rcases a with ⟨i,g⟩
      rcases b with ⟨j,h⟩
      change i=j at index
      subst j
      have ee : Edge.map (f i) g=Edge.map (f i) h := eq
      exact congrArg (fun e => Sigma.mk i e) (map_edge_inj (f i) ee)
    · obtain ⟨s,hs,_,sa⟩ := terminal_final P B ok leafEdges ha pa
      have bOld := internal_final P B ok pb
      have e' : oldName P b=Orientation.name s.edge := bOld.symm.trans (e.symm.trans sa)
      exact False.elim (disjoint _ (toOld hb pb) (e'.symm ▸ toRest hs))
    · obtain ⟨t,ht,_,tb⟩ := terminal_final P B ok leafEdges hb pb
      have aOld := internal_final P B ok pa
      have e' : oldName P a=Orientation.name t.edge := aOld.symm.trans (e.trans tb)
      exact False.elim (disjoint _ (toOld ha pa) (e'.symm ▸ toRest ht))
    · have aOld := internal_final P B ok pa
      have bOld := internal_final P B ok pb
      exact eq_of_nodup_key _ _ oldDistinct (List.mem_filter.mpr ⟨ha,pa⟩)
        (List.mem_filter.mpr ⟨hb,pb⟩) (aOld.symm.trans (e.trans bOld))
  exact ⟨⟨f,real ▸ nodup_key_of_injective_on _ _ (occurrences_unique F) inj⟩⟩

end BHPT.Leaf
