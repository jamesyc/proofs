module
public import BHPT.SmallCoreSpecialPalettes

@[expose] public section

namespace BHPT.SmallCore
namespace PartialEmbedding

/-- Reconstruct both original vertices from an actual named payment,
even when normalization reverses their order. -/
theorem payment_contact {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (f : PartialEmbedding G H live) (owner : Edge v → Bool) {x y : Fin w}
    (hit : Orientation.name (x,y)∈(f.payment owner).map Subtype.val) :
    ∃ u∈live,∃ z∈live,f.image u=x ∧ f.image z=y ∧ G.Adj u z := by
  obtain ⟨e,paid,key⟩ := List.mem_map.mp hit
  obtain ⟨s,_,hs⟩ := List.mem_map.mp paid
  subst e
  have own := mem_ownedSource.mp s.property
  have edge : G.Adj s.val.low s.val.high := ⟨s.val,own.1,.inl ⟨rfl,rfl⟩⟩
  have hkey : Orientation.name ((f.transport s).low,(f.transport s).high)=
      Orientation.name (x,y) := by
    have le : (Edge.low (f.transport s)).val≤(Edge.high (f.transport s)).val := Nat.le_of_lt (f.transport s).property
    rw [Orientation.name,ite_eq_left le]
    exact key
  rcases f.transport_ends s with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases Leaf.sorted_name_inj hkey with ⟨c,d⟩|⟨c,d⟩
  · exact ⟨s.val.low,own.2.1,s.val.high,own.2.2.1,a.symm.trans c,b.symm.trans d,edge⟩
  · exact ⟨s.val.high,own.2.2.1,s.val.low,own.2.1,b.symm.trans d,a.symm.trans c,G.adj_symm edge⟩
  · exact ⟨s.val.high,own.2.2.1,s.val.low,own.2.1,b.symm.trans c,a.symm.trans d,G.adj_symm edge⟩
  · exact ⟨s.val.low,own.2.1,s.val.high,own.2.2.1,a.symm.trans d,b.symm.trans c,edge⟩

end PartialEmbedding

namespace Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev Primary := primaryLabels F m p D

/-- An original special site's payment footprint. The
exceptional region is E, P, W₀. A paired primary has secondary
sites in W₀ or W_D; a guest with no pivot can also be placed
solely in W_D. Its flags say nothing about existence of a valid placement. -/
inductive EarlyFootprint {v : Nat} (live : List (Fin v)) (image : Fin v→Host (m:=m) (p:=p)) : Prop
  | outer (range : ∀ u∈live,image u∈Z.outerLabels)
  | paired (a : Fin (m+1)) (aU : a∈excluded F m D) (root : Fin v)
      (atRoot : image root=activeHost p a)
      (range : ∀ u∈live,u≠root→image u∈Z.restLabels)
  | partner (a : Fin (m+1)) (aU : a∈excluded F m D) (root : Fin v)
      (atRoot : image root=activeHost p a)
      (range : ∀ u∈live,u≠root→image u∈Z.dedicatedLabels)
  | dedicatedOnly (range : ∀ u∈live,image u∈Z.dedicatedLabels)

theorem EarlyFootprint.no_high {v : Nat} {live : List (Fin v)}
    {image : Fin v→Host (m:=m) (p:=p)} (plan : Z.EarlyFootprint live image)
    (u : Fin v) (hu : u∈live) : image u∉Z.highLabels := by
  have root_clear {a : Fin (m+1)} (aU : a∈excluded F m D) :
      activeHost p a∉Z.highLabels := Z.excluded_outside_high_donors aU
  cases plan with
  | dedicatedOnly range => exact fun h => Z.high_outside_dedicated h (range u hu)
  | outer range => exact fun h => Z.high_outside_outer h (range u hu)
  | paired _ aU r eq range =>
    by_cases same : u=r
    · exact fun h => root_clear aU (eq ▸ (same ▸ h))
    · exact fun h => Z.high_outside_outer h (List.mem_append_right _ (range u hu same))
  | partner _ aU r eq range =>
    by_cases same : u=r
    · exact fun h => root_clear aU (eq ▸ (same ▸ h))
    · exact fun h => Z.high_outside_dedicated h (range u hu same)

theorem EarlyFootprint.at_primary {v : Nat} {live : List (Fin v)}
    {image : Fin v→Host (m:=m) (p:=p)} (plan : Z.EarlyFootprint live image)
    {u z : Fin v} (hu : u∈live) (hz : z∈live) (ne : u≠z)
    (key : image u∈Primary (F:=F) (m:=m) (p:=p) (D:=D)) :
    image z∈Z.donorLabels := by
  cases plan with
  | dedicatedOnly range => exact False.elim (Z.dedicated_outside_primary (range u hu) key)
  | outer range => exact False.elim (Z.primary_outside_outer key (range u hu))
  | paired _ _ r _ range =>
    have atR : u=r := Classical.byContradiction (fun h => Z.primary_outside_outer key
      (List.mem_append_right _ (range u hu h)))
    exact Z.rest_sub_donors (range z hz (fun e => ne (atR.trans e.symm)))
  | partner _ _ r _ range =>
    have atR : u=r := Classical.byContradiction (fun h => Z.dedicated_outside_primary (range u hu h) key)
    exact Z.dedicated_sub_donors (range z hz (fun e => ne (atR.trans e.symm)))

/-- A sequence of genuine, original-graph payments. Each new embedding
is an embedding into the host after the entire previous physical debit.
The constructor does not accept a bare list of purported edge receipts. -/
inductive EarlyRun (H : Graph (m+1+p)) : List (Edge (m+1+p)) → List (Edge (m+1+p)) → Type
  | nil (base) : EarlyRun H base []
  | add (base : List (Edge (m+1+p))) {prev} (older : EarlyRun H base prev)
      {v : Nat} (src : Graph v) (live : List (Fin v))
      (loc : PartialEmbedding src (debitForest H (base++prev)) live)
      (owner : Edge v→Bool) (footprint : Z.EarlyFootprint live loc.image) :
        EarlyRun H base (prev++loc.payment owner)

theorem EarlyRun.disjoint {H : Graph (m+1+p)} {base new} (run : Z.EarlyRun H base new)
    (nd : base.Nodup) : (base++new).Nodup := by
  induction run with
  | nil => simpa using nd
  | add _ _ _ loc owner _ ih =>
    simpa only [List.append_assoc] using pay_after_debit H _ ih loc owner

theorem EarlyRun.host {H : Graph (m+1+p)} {base new} (run : Z.EarlyRun H base new)
    (sub : base⊆H.edges) : base++new⊆H.edges := by
  induction run with
  | nil => simpa using sub
  | add _ _ _ loc owner _ ih =>
    intro e h
    rw [←List.append_assoc] at h
    rcases List.mem_append.mp h with old|next
    · exact ih old
    · exact (mem_debitForest.mp (loc.payment_available owner next)).1

theorem EarlyRun.no_high {H : Graph (m+1+p)} {base new} (run : Z.EarlyRun H base new)
    {x y : Host (m:=m) (p:=p)} (hx : x∈Z.highLabels) :
    Orientation.name (x,y)∉new.map Subtype.val := by
  induction run with
  | nil => simp
  | add _ _ _ loc owner footprint ih =>
    intro hit
    rw [List.map_append,List.mem_append] at hit
    rcases hit with old|next
    · exact ih old
    · obtain ⟨u,um,_,_,eq,_,_⟩ := loc.payment_contact owner next
      exact EarlyFootprint.no_high Z footprint u um (eq.symm ▸ hx)

theorem EarlyRun.primary_donor {H : Graph (m+1+p)} {base new} (run : Z.EarlyRun H base new)
    {x y : Host (m:=m) (p:=p)} (hx : x∈Primary (F:=F) (m:=m) (p:=p) (D:=D))
    (hit : Orientation.name (x,y)∈new.map Subtype.val) : y∈Z.donorLabels := by
  induction run with
  | nil => exact False.elim (List.not_mem_nil hit)
  | add _ _ _ loc owner footprint ih =>
    rw [List.map_append,List.mem_append] at hit
    rcases hit with old|next
    · exact ih old
    · obtain ⟨u,um,z,zm,a,b,edge⟩ := loc.payment_contact owner next
      have ne : u≠z := by
        intro eq
        subst z
        exact (Graph.adj_irrefl _ _) edge
      exact b ▸ EarlyFootprint.at_primary Z footprint um zm ne (a.symm ▸ hx)

end Regular.Layout
end BHPT.SmallCore
