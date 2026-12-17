module
public import BHPT.SmallCoreGiantForestNative

@[expose] public section

/-! Contacts of previous giant forests are tracked by exact low images
and immutable seed owners. Same-bin overlap is excluded by a literal
blacklist rather than asserting independently fresh contacts. -/
namespace BHPT.SmallCore
namespace PartialEmbedding

theorem low_payment_contact {G : Graph v} {H : Graph w}
    {low fixed : List (Fin v)} (f : PartialEmbedding G H (low++fixed))
    {R : List (Fin w)} (inR : ∀ u∈low,f.image u∈R) {x y : Fin w}
    (yOut : y∉R) (pay : Orientation.name (x,y)∈f.lowPayment.map Subtype.val) :
    x∈low.map f.image ∧ y∈fixed.map f.image := by
  obtain ⟨e,em,name⟩ := List.mem_map.mp pay
  obtain ⟨d,_,de⟩ := List.mem_map.mp em
  have ends := f.transport_ends d
  have s := mem_ownedSource.mp d.property
  have d0 := List.mem_append.mp s.2.1
  have d1 := List.mem_append.mp s.2.2.1
  have own : d.val.low∈low ∨ d.val.high∈low := of_decide_eq_true s.2.2.2
  have edgeName : Orientation.name (Edge.low e,Edge.high e)=Orientation.name (x,y) := by
    change (if e.val.1.val≤e.val.2.val then e.val else e.val.swap)=_
    rw [ite_eq_left (Nat.le_of_lt e.property)]
    exact name
  have eq := Leaf.sorted_name_inj edgeName
  rw [←de] at eq
  have aligned : (f.image d.val.low=x ∧ f.image d.val.high=y) ∨
      (f.image d.val.low=y ∧ f.image d.val.high=x) := by
    rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rcases eq with ⟨c,d⟩|⟨c,d⟩
    · exact .inl ⟨a.symm.trans c,b.symm.trans d⟩
    · exact .inr ⟨a.symm.trans c,b.symm.trans d⟩
    · exact .inr ⟨a.symm.trans d,b.symm.trans c⟩
    · exact .inl ⟨a.symm.trans d,b.symm.trans c⟩
  rcases aligned with ⟨a,b⟩|⟨a,b⟩
  · have highNot : d.val.high∉low := fun l => yOut (b ▸ inR _ l)
    exact ⟨List.mem_map.mpr ⟨_,own.resolve_right highNot,a⟩,
      List.mem_map.mpr ⟨_,d1.resolve_left highNot,b⟩⟩
  · have lowNot : d.val.low∉low := fun l => yOut (a ▸ inR _ l)
    exact ⟨List.mem_map.mpr ⟨_,own.resolve_left lowNot,b⟩,
      List.mem_map.mpr ⟨_,d0.resolve_left lowNot,a⟩⟩

end PartialEmbedding

namespace Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable {J : Family k}
  (fixed low : (i : Fin k) → List (Fin (J i).order))
  (start : (i : Fin k) → PartialEmbedding (J i).graph (Edge.graphComplete (m+1+p)) (fixed i))

/-- Proof-owned row for one immutable giant guest. The actual partial
embedding recovers its occupied addresses and all paid edges. -/
structure GiantForestRow (i : Fin k) where
  host : Graph (m+1+p)
  embedding : PartialEmbedding (J i).graph host (low i++fixed i)
  stable : ∀ v∈fixed i,embedding.image v=(start i).image v
  regular : ∀ v∈low i,embedding.image v∈Z.regLabels
  safe : Z.CrossDebitSafe C embedding.lowPayment
  degree : ∀ x∈Z.regLabels,
    (embedding.paymentGraph (PartialEmbedding.lowOwner (low i))).degree x≤
      forestLoad (forestCharges (J i).graph (low i) embedding.image) x

variable {Z C fixed low start}

def GiantForestRow.labels {i : Fin k} (Q : Z.GiantForestRow C fixed low start i) :=
  (low i).map Q.embedding.image

abbrev GiantForestRow.paid {i : Fin k} (Q : Z.GiantForestRow C fixed low start i) :=
  Q.embedding.lowPayment

def GiantForestRow.charges {i : Fin k} (Q : Z.GiantForestRow C fixed low start i) :=
  forestCharges (J i).graph (low i) Q.embedding.image

theorem GiantForestRow.contact {i : Fin k} (Q : Z.GiantForestRow C fixed low start i)
    {x y : Fin (m+1+p)} (notR : y∉Z.regLabels)
    (paid : Orientation.name (x,y)∈Q.paid.map Subtype.val) :
    x∈Q.labels ∧ y∈(fixed i).map (start i).image := by
  obtain ⟨lx,h⟩ := Q.embedding.low_payment_contact Q.regular notR paid
  obtain ⟨z,zm,eq⟩ := List.mem_map.mp h
  exact ⟨lx,List.mem_map.mpr ⟨z,zm,(Q.stable _ zm).symm.trans eq⟩⟩

abbrev GiantForestTrace := List ((i : Fin k) × Z.GiantForestRow C fixed low start i)

def giantBinBlacklist (bin : Fin k→Fin (m+1+p)) (i : Fin k)
    (L : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start)) :=
  (L.filter (fun r => decide (bin r.1=bin i))).flatMap (fun r => r.2.labels)

theorem giant_trace_attach (bin : Fin k→Fin (m+1+p)) (i : Fin k)
    (L : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start))
    (base : List (Edge (m+1+p)))
    (noSelf : ∀ r∈L,r.1≠i)
    (seedSeparate : ∀ j, j≠i → ∀ v∈fixed i,∀ u∈fixed j,
      (start i).image v=(start j).image u → bin j=bin i)
    (seedOutside : ∀ v∈fixed i,(start i).image v∉Z.regLabels)
    (baseFresh : ∀ x∈Z.regLabels,∀ v∈fixed i,
      Orientation.name (x,(start i).image v)∉base.map Subtype.val)
    {x : Fin (m+1+p)} (xr : x∈Z.regLabels)
    (xFree : x∉giantBinBlacklist bin i L)
    {v : Fin (J i).order} (vf : v∈fixed i) :
    Orientation.name (x,(start i).image v)∉
      (base++L.flatMap (fun r => r.2.paid)).map Subtype.val := by
  rw [List.map_append,List.mem_append]
  rintro h
  rcases h with h|h
  · exact baseFresh x xr v vf h
  · obtain ⟨e,em,eq⟩ := List.mem_map.mp h
    obtain ⟨r,rm,ep⟩ := List.mem_flatMap.mp em
    obtain ⟨touch,c⟩ := r.2.contact (seedOutside v vf) (List.mem_map.mpr ⟨e,ep,eq⟩)
    obtain ⟨u,um,ue⟩ := List.mem_map.mp c
    have b := seedSeparate r.1 (noSelf r rm) v vf u um ue.symm
    exact xFree (List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨rm,decide_eq_true b⟩,touch⟩)

end Regular.Layout
end BHPT.SmallCore
