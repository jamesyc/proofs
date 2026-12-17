module
public import BHPT.SmallCoreExceptionalFrameCharges
public import BHPT.SmallCoreAssistedDegreeForecast

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner ExceptionalSpread Regular.Layout.SpreadMarch
variable {w : Nat} {T : Tree} {G H : Graph w} {prior live : List (Fin T.order)}

def newCore (T : Tree) (prior live : List (Fin T.order)) :=
  T.coreLabels.filter (fun u => decide (u∈live ∧ u∉prior))

theorem newCore_sub : newCore T prior live⊆live :=
  fun _ h => (of_decide_eq_true (List.mem_filter.mp h).2 : _ ∧ _).1

private def restrict_core (f : PartialEmbedding T.graph H live) :
    PartialEmbedding T.graph H (newCore T prior live) :=
  ⟨f.image,fun hu hv => f.injectiveOn (newCore_sub hu) (newCore_sub hv),
    fun hu hv => f.adjacent (newCore_sub hu) (newCore_sub hv)⟩

/-- Account only newly placed original core vertices, not the previous
core or any leaf already paid by one of the original auxiliary rows. -/
noncomputable def coreDelta (f : PartialEmbedding T.graph H live) (W : List (Fin w))
    (prior : List (Fin T.order)) (fare : Fin T.order→Nat) :=
  prepay (restrict_core (prior:=prior) f) W fare

noncomputable abbrev tipDelta (f : PartialEmbedding T.graph H live) (W : List (Fin w))
    (prior : List (Fin T.order)) := coreDelta f W prior (tipCount T)

noncomputable abbrev degreeDelta (f : PartialEmbedding T.graph H live) (W : List (Fin w))
    (prior : List (Fin T.order)) := coreDelta f W prior T.coreGraph.degree

theorem tip_delta_split (old : PartialEmbedding T.graph G prior) (f : PartialEmbedding T.graph H live)
    (W : List (Fin w)) (sub : prior⊆live) (same : ∀ u∈prior,f.image u=old.image u) :
    (tipDelta f W prior++tipChargeOn old W).Perm (tipChargeOn f W) := by
  let L := newCore T prior live
  let a := L.filter (fun u => decide (f.image u∈W))
  let b := T.coreLabels.filter (fun u => decide (u∈prior ∧ old.image u∈W))
  let c := T.coreLabels.filter (fun u => decide (u∈live ∧ f.image u∈W))
  have na : a.Nodup := ((List.nodup_finRange T.order).filter _ |>.filter _).filter _
  have nb : b.Nodup := (List.nodup_finRange T.order).filter _ |>.filter _
  have nc : c.Nodup := (List.nodup_finRange T.order).filter _ |>.filter _
  have apart : ∀ u∈a,∀ v∈b,u≠v := by
    intro u um v vm eq
    have h : u∉prior := (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp um).1).2 : _ ∧ _).2
    exact h (eq.symm ▸ (of_decide_eq_true (List.mem_filter.mp vm).2 : _ ∧ _).1)
  have split : (a++b).Perm c := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨na,nb,apart⟩) nc).mpr
    intro u
    have ea : u∈a ↔ u∈T.coreLabels ∧ (u∈live ∧ u∉prior) ∧ f.image u∈W := by
      simp only [a,L,newCore,List.mem_filter,decide_eq_true_eq]
      exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩
    have eb : u∈b ↔ u∈T.coreLabels ∧ u∈prior ∧ old.image u∈W := by
      simp [b]
    have ec : u∈c ↔ u∈T.coreLabels ∧ u∈live ∧ f.image u∈W := by
      simp [c]
    rw [List.mem_append,ea,eb,ec]
    constructor
    · rintro (⟨core,⟨live,_⟩,host⟩|⟨core,before,host⟩)
      · exact ⟨core,live,host⟩
      · exact ⟨core,sub before,by simpa only [same _ before] using host⟩
    · rintro ⟨core,live,host⟩
      by_cases before : u∈prior
      · exact .inr ⟨core,before,(same _ before) ▸ host⟩
      · exact .inl ⟨core,⟨live,before⟩,host⟩
  change (a.map (fun u => (f.image u,tipCount T u))++b.map (fun u => (old.image u,tipCount T u))).Perm _
  have eq : b.map (fun u => (old.image u,tipCount T u))=b.map (fun u => (f.image u,tipCount T u)) := by
    apply List.map_congr_left
    intro u um
    rw [same _ (of_decide_eq_true (List.mem_filter.mp um).2 : _ ∧ _).1]
  rw [eq,←List.map_append]
  exact split.map _

theorem core_delta_cap (f : PartialEmbedding T.graph H live) (W : List (Fin w))
    (fare : Fin T.order→Nat) (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (load : ∀ y,forestLoad bill y≤threshold+bump)
    (price : ∀ u∈T.coreLabels,u∈live→u∉prior→fare u≤bump)
    (avoid : ∀ u∈T.coreLabels,u∈live→u∉prior→f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (coreDelta f W prior fare++bill) y≤threshold+bump := by
  apply ExceptionalSelected.DonorMeters.prepay_caps (restrict_core (prior:=prior) f) W
    ((List.nodup_finRange T.order).filter _ |>.filter _) bill fare threshold bump load
  · intro u um _
    have h := List.mem_filter.mp um
    exact price u h.1 (of_decide_eq_true h.2 : _ ∧ _).1 (of_decide_eq_true h.2 : _ ∧ _).2
  · intro u um hw
    have h := List.mem_filter.mp um
    exact avoid u h.1 (of_decide_eq_true h.2 : _ ∧ _).1 (of_decide_eq_true h.2 : _ ∧ _).2 hw

theorem tip_delta_cap (f : PartialEmbedding T.graph H live) (W : List (Fin w))
    (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (load : ∀ y,forestLoad bill y≤threshold+bump)
    (price : ∀ u∈T.coreLabels,u∈live→u∉prior→tipCount T u≤bump)
    (avoid : ∀ u∈T.coreLabels,u∈live→u∉prior→f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (tipDelta f W prior++bill) y≤threshold+bump :=
  core_delta_cap f W (tipCount T) bill threshold bump load price avoid

theorem degree_delta_room (f : PartialEmbedding T.graph H live) (W : List (Fin w)) :
    mass (degreeDelta f W prior) Prod.snd≤2*T.coreGraph.edges.length :=
  prepay_core_mass (restrict_core (prior:=prior) f) W ((List.nodup_finRange _).filter _ |>.filter _)
    (fun _ h => (List.mem_filter.mp h).1)

theorem degree_delta_split (old : PartialEmbedding T.graph G prior) (f : PartialEmbedding T.graph H live)
    (W : List (Fin w)) (sub : prior⊆live) (same : ∀ u∈prior,f.image u=old.image u)
    (now : live⊆T.coreLabels) (pn : prior.Nodup) (ln : live.Nodup) :
    ((degreeDelta f W prior)++prepay old W T.coreGraph.degree).Perm (prepay f W T.coreGraph.degree) := by
  let L := newCore T prior live
  have main : (L++prior).Perm live := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨
      ((List.nodup_finRange T.order).filter _ |>.filter _),pn,?_⟩) ln).mpr
    · intro u
      constructor
      · intro h
        exact (List.mem_append.mp h).elim (fun hm => newCore_sub (T:=T) (prior:=prior) (live:=live) hm) (fun hm => sub hm)
      · intro h
        by_cases before : u∈prior
        · exact List.mem_append_right _ before
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨now h,decide_eq_true ⟨h,before⟩⟩)
    · intro u um v vm eq
      exact (of_decide_eq_true (List.mem_filter.mp um).2 : _ ∧ _).2 (eq.symm ▸ vm)
  unfold degreeDelta coreDelta prepay
  change ((L.filter (fun u => decide (f.image u∈W))).map _++ (prior.filter (fun u => decide (old.image u∈W))).map _).Perm _
  have oldEq : (prior.filter (fun u => decide (old.image u∈W))).map (fun u=>(old.image u,T.coreGraph.degree u)) =
      (prior.filter (fun u => decide (f.image u∈W))).map (fun u=>(f.image u,T.coreGraph.degree u)) := by
    have fil : prior.filter (fun u => decide (old.image u∈W))=prior.filter (fun u => decide (f.image u∈W)) := by
      apply List.filter_congr
      intro u z
      rw [same _ z]
    rw [fil]
    apply List.map_congr_left
    intro u z
    rw [same _ (List.mem_filter.mp z).1]
  simp only [restrict_core]
  rw [oldEq,←List.map_append,←List.filter_append]
  exact (main.filter _).map _

theorem tip_delta_room (f : PartialEmbedding T.graph H live) (W : List (Fin w))
    (large : 2≤T.size) : mass (tipDelta f W prior) Prod.snd≤T.size := by
  unfold tipDelta
  rw [coreDelta,prepay,bill_sum]
  let L := (newCore T prior live).filter (fun u => decide ((restrict_core (prior:=prior) f).image u∈W))
  have nd : L.Nodup := ((List.nodup_finRange T.order).filter _ |>.filter _).filter _
  have sub : L⊆T.coreLabels := fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have h := mass_sub nd ((List.nodup_finRange T.order).filter _) sub (tipCount T)
  change mass L (tipCount T)≤mass T.coreLabels (tipCount T) at h
  have s := tip_partition T large
  change mass L (tipCount T)≤_
  omega

theorem tip_mask_room (bill : List (Fin w×Nat)) {τ k : Nat}
    (pos : 0<τ) (price : mass bill Prod.snd≤τ*k) :
    (busyForest bill τ).length≤k :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (busyForest_count bill τ) price) pos

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.MultiLeaf
open Assisted
variable {g w : Nat} {A : Fin g→Tree}

/-- A completed chronological invoice bounds every remaining original
leaf without reconstructing or replacing a single owner ticket. -/
theorem wait_le_original_tips {U : List (Fin g)} {H : Graph w}
    (frames : (x : Fin g)→Frame (A x) H) (W : List (Fin w))
    (large : ∀ x∈U,2≤(A x).size)
    (covers : ∀ x∈U,(A x).coreLabels⊆(frames x).live) {y : Fin w} (yw : y∈W) :
    mass U (fun x=>(frames x).waitAt y)≤
      forestLoad (U.flatMap (fun x=>tipCharge (frames x).placed W)) y := by
  induction U with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have a := (frames x).waitAt_le_tipCharge (frames x).placed W
      (large x List.mem_cons_self) (covers x List.mem_cons_self) (fun _ _ => rfl) yw
    have b := ih (fun u um => large u (List.mem_cons_of_mem _ um))
      (fun u um => covers u (List.mem_cons_of_mem _ um))
    change (frames x).waitAt y+mass xs (fun u=>(frames u).waitAt y)≤_
    rw [List.flatMap_cons]
    unfold forestLoad
    rw [mass_append_exact]
    exact Nat.add_le_add a b
end BHPT.SmallCore.MultiLeaf
