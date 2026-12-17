module
public import BHPT.SmallCorePartnerCore

@[expose] public section

namespace BHPT.SmallCore

theorem debit_targets_add (A B : List (Edge w)) (x : Fin w) :
    debitTargets (A++B) x=debitTargets A x++debitTargets B x := by
  simp [debitTargets]

namespace PartialEmbedding
variable {G : Graph v} {H : Graph w} {live : List (Fin v)}
variable (f : PartialEmbedding G H live) (owner : Edge v→Bool)

private theorem map_image_contact (s : OwnedSource G live owner) :
    Orientation.name (f.image s.val.low,f.image s.val.high)=(f.transport s).val := by
  exact (Leaf.name_ofDistinct _).symm

theorem payment_debit_charge {x : Fin w} {u : Fin v} (ul : u∈live) (ux : f.image u=x) :
    (debitTargets (f.payment owner) x).length≤(G.induce live).degree u := by
  let inc := (f.payment owner).filter (fun e => decide (x=e.low ∨ x=e.high))
  let names := inc.map (fun (e : Edge w) => e.val)
  let raw := (G.induce live).edges.filter (fun e => decide (u=e.low ∨ u=e.high))
  have nd : names.Nodup :=
    List.Pairwise.map _ (fun a b ne eq => ne (Subtype.ext eq)) ((f.payment_nodup owner).filter _)
  have sub : names⊆raw.map (fun e => Orientation.name (f.image e.low,f.image e.high)) := by
    intro a h
    obtain ⟨e,hm,eq⟩ := List.mem_map.mp h
    obtain ⟨pay,atX⟩ := List.mem_filter.mp hm
    obtain ⟨s,_,es⟩ := List.mem_map.mp pay
    have own := mem_ownedSource.mp s.property
    have xEndpoint : x=(f.transport s).low ∨ x=(f.transport s).high :=
      es.symm ▸ of_decide_eq_true atX
    have sourceEndpoint : u=s.val.low ∨ u=s.val.high := by
      rcases f.transport_ends s with ⟨b,c⟩|⟨b,c⟩ <;> rcases xEndpoint with e|e
      · exact .inl (f.injectiveOn ul own.2.1 (ux.trans (e.trans b)))
      · exact .inr (f.injectiveOn ul own.2.2.1 (ux.trans (e.trans c)))
      · exact .inr (f.injectiveOn ul own.2.2.1 (ux.trans (e.trans c)))
      · exact .inl (f.injectiveOn ul own.2.1 (ux.trans (e.trans b)))
    refine List.mem_map.mpr ⟨s.val,List.mem_filter.mpr ⟨?_,decide_eq_true sourceEndpoint⟩,?_⟩
    · exact (G.mem_induce live s.val).mpr ⟨own.1,own.2.1,own.2.2.1⟩
    · exact (f.map_image_contact owner s).trans ((congrArg Subtype.val es).trans eq)
  exact by simpa only [names,debitTargets,inc,raw,Graph.degree,List.length_map] using nd.length_le_of_subset sub

theorem payment_debit_zero {x : Fin w} (none : ∀ u∈live,f.image u≠x) :
    debitTargets (f.payment owner) x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y mem
  obtain ⟨e,hm,_⟩ := List.mem_map.mp mem
  obtain ⟨pay,atX⟩ := List.mem_filter.mp hm
  obtain ⟨s,_,es⟩ := List.mem_map.mp pay
  have own := mem_ownedSource.mp s.property
  have xEndpoint : x=(f.transport s).low ∨ x=(f.transport s).high :=
    es.symm ▸ of_decide_eq_true atX
  rcases f.transport_ends s with ⟨b,c⟩|⟨b,c⟩ <;> rcases xEndpoint with a|a
  · exact none _ own.2.1 (a.trans b).symm
  · exact none _ own.2.2.1 (a.trans c).symm
  · exact none _ own.2.2.1 (a.trans c).symm
  · exact none _ own.2.1 (a.trans b).symm

end PartialEmbedding
end BHPT.SmallCore
