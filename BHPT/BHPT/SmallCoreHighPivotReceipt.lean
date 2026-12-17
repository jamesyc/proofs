module
public import BHPT.SmallCoreHighPivotSeed

@[expose] public section

namespace BHPT.SmallCore.HighPivotPlacement
variable {F : Family m} {D v : Nat} {pivot : (i : Fin m)→Option (Fin (F i).order)}
  {roots : (i : Fin m)→Fin (F i).order} {Y₀ Y₁ : List (Fin v)}
variable (P : HighPivotPlacement F D pivot roots Y₀ Y₁)

abbrev SeedSrc (i : Fin m) :=
  PartialEmbedding.OwnedSource (F i).graph (seedLive F D pivot i) (fun _ => true)

variable {H : Graph v} (fallback : Fin v)
variable (highFree : ∀ x∈Y₀,∀ y∈Y₁,H.Adj x y)
variable (pivotFree : ∀ i x,pivot i=some x→∀ y∈Y₀++Y₁,H.Adj (P.bin i) y)

noncomputable def seedPaid (i : Fin m) (e : SeedSrc (F:=F) (D:=D) (pivot:=pivot) i) : Edge v :=
  (P.seedEmbedding H fallback i highFree pivotFree).transport e

theorem seed_paid_source (i : Fin m) (e : SeedSrc (F:=F) (D:=D) (pivot:=pivot) i) :
    (∃ z : HighOriginalEdge F D (keepNonpivot F pivot),
      z.origin=⟨i,e.val⟩ ∧ P.donor.payEdge z=P.seedPaid fallback highFree pivotFree i e) ∨
    (∃ z : PivotSpoke F D pivot,
      z.origin=⟨i,e.val⟩ ∧ P.paySpoke z=P.seedPaid fallback highFree pivotFree i e) := by
  have a := PartialEmbedding.mem_ownedSource.mp e.property
  have key : (P.seedPaid fallback highFree pivotFree i e).val=
      Orientation.name (P.seedImage fallback i e.val.low,P.seedImage fallback i e.val.high) :=
    Leaf.name_ofDistinct (fun h => e.val.low_ne_high (P.seed_injective fallback a.2.1 a.2.2.1 h))
  rcases P.seed_source_name fallback i e.val a.1 a.2.1 a.2.2.1 with ⟨z,org,eq⟩|⟨z,org,eq⟩
  · exact Or.inl ⟨z,org,Subtype.ext (eq.trans key.symm)⟩
  · exact Or.inr ⟨z,org,Subtype.ext (eq.trans key.symm)⟩

theorem seed_paid_injective {i j : Fin m}
    (e : SeedSrc (F:=F) (D:=D) (pivot:=pivot) i)
    (f : SeedSrc (F:=F) (D:=D) (pivot:=pivot) j)
    (eq : P.seedPaid fallback highFree pivotFree i e=P.seedPaid fallback highFree pivotFree j f) :
    (⟨i,e.val⟩ : Leaf.Occurrence F)=⟨j,f.val⟩ := by
  rcases P.seed_paid_source fallback highFree pivotFree i e with ⟨a,ao,ae⟩|⟨a,ao,ae⟩ <;>
    rcases P.seed_paid_source fallback highFree pivotFree j f with ⟨c,co,ce⟩|⟨c,co,ce⟩
  · exact ao.symm.trans ((P.donor.high_edge_injective a c (ae.trans (eq.trans ce.symm))).trans co)
  · exact False.elim (P.high_and_spoke_disjoint c a (ce.trans (eq.symm.trans ae.symm)))
  · exact False.elim (P.high_and_spoke_disjoint a c (ae.trans (eq.trans ce.symm)))
  · exact ao.symm.trans ((P.spoke_injective a c (ae.trans (eq.trans ce.symm))).trans co)

noncomputable def seedPayments : List (Edge v) :=
  (List.finRange m).flatMap fun i => (P.seedEmbedding H fallback i highFree pivotFree).payment (fun _ => true)

theorem seed_payments_nodup : (P.seedPayments fallback highFree pivotFree).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => (P.seedEmbedding H fallback i highFree pivotFree).payment_nodup _,?_⟩
  apply (List.nodup_finRange m).imp
  intro i j ne e em f fm eq
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp em
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp fm
  exact ne (congrArg Sigma.fst (P.seed_paid_injective fallback highFree pivotFree u w eq))

theorem seed_payments_available : P.seedPayments fallback highFree pivotFree⊆H.edges := by
  intro e em
  obtain ⟨i,_,ei⟩ := List.mem_flatMap.mp em
  exact (P.seedEmbedding H fallback i highFree pivotFree).payment_available _ ei

theorem seed_payments_provenance {e : Edge v}
    (em : e∈P.seedPayments fallback highFree pivotFree) :
    (∃ z : HighOriginalEdge F D (keepNonpivot F pivot),P.donor.payEdge z=e) ∨
    (∃ z : PivotSpoke F D pivot,P.paySpoke z=e) := by
  obtain ⟨i,_,ei⟩ := List.mem_flatMap.mp em
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ei
  rcases P.seed_paid_source fallback highFree pivotFree i k with ⟨z,_,eq⟩|⟨z,_,eq⟩
  · exact Or.inl ⟨z,eq⟩
  · exact Or.inr ⟨z,eq⟩

noncomputable def pivotHighLabels (x : Fin v) : List (Fin v) := by
  classical
  exact ((highSites F D (keepNonpivot F pivot)).attach.filter
    (fun z => decide (P.bin z.val.1=x ∧ ∃ u,pivot z.val.1=some u))).map P.donor.image

theorem pivot_high_labels_nd (x : Fin v) : (P.pivotHighLabels x).Nodup := by
  classical
  let L := (highSites F D (keepNonpivot F pivot))
  have nd : (L.attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]
    exact highSites_nodup F D _
  have a := List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) nd
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (P.donor.injective eq)) (a.filter _)

theorem pivot_high_in_donors (x : Fin v) : P.pivotHighLabels x⊆Y₀++Y₁ := by
  intro y ym
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ym
  exact P.donor.in_union z

theorem pivot_pay_skip (z : PivotSpoke F D pivot) :
    P.donor.image z.tip∈P.pivotHighLabels (P.bin z.origin.1) := by
  classical
  apply List.mem_map.mpr
  exact ⟨z.tip,List.mem_filter.mpr ⟨List.mem_attach _ _,decide_eq_true ⟨rfl,z.root,z.fixed⟩⟩,rfl⟩

/-- The real high/pivot payment roster has exactly the relevant
primary-to-fringe provenance: on contact with any label outside the
high donor palettes, that endpoint is necessarily a pivot and the
other endpoint belongs to its own indexed high-site skip list. -/
theorem seed_primary_skip {x y : Fin v} (xOutside : x∉Y₀++Y₁)
    (used : Orientation.name (x,y)∈(P.seedPayments fallback highFree pivotFree).map Subtype.val) :
    y∈P.pivotHighLabels x := by
  obtain ⟨e,em,key⟩ := List.mem_map.mp used
  rcases P.seed_payments_provenance fallback highFree pivotFree em with ⟨z,rfl⟩|⟨z,rfl⟩
  · rw [HighPlacement.payEdge,Leaf.name_ofDistinct] at key
    rcases Leaf.sorted_name_inj key with ⟨h,_⟩|⟨_,h⟩
    · exact False.elim (xOutside (h ▸ P.donor.in_union z.low))
    · exact False.elim (xOutside (h ▸ P.donor.in_union z.high))
  · rw [paySpoke,Leaf.name_ofDistinct] at key
    rcases Leaf.sorted_name_inj key with ⟨h,q⟩|⟨_,h⟩
    · exact h ▸ q ▸ P.pivot_pay_skip z
    · exact False.elim (xOutside (h ▸ P.donor.in_union z.tip))

end BHPT.SmallCore.HighPivotPlacement
