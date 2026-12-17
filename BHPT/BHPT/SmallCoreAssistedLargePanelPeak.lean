module
public import BHPT.SmallCoreAssistedLargeCharge

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
    (X : LargeAssistedSource U p m) {Q C W : List (Fin w)}
    {H : Graph w} (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps))

private theorem weight_at (x : Fin w) (u : Fin T.order)
    (um : u∈X.main.g₀::X.main.g₁::X.main.centers) (atX : f.image u=x) :
    forestLoad (X.weightBill f) x=tipCount T u := by
  let S := X.main.g₀::X.main.g₁::X.main.centers
  have live (i : Fin T.order) (hi : i∈S) : i∈finalLive X.fixed X.steps :=
    X.core_bundle_live i (List.mem_cons_of_mem _ hi)
  have sub : (S.filter (fun i => decide (f.image i=x))).Perm [u] := by
    apply (List.perm_ext_iff_of_nodup (X.main.sites_nodup.filter _) (by simp)).mpr
    intro i
    rw [List.mem_filter]
    constructor
    · rintro ⟨h,e⟩
      exact List.mem_singleton.mpr (f.injectiveOn (live i h) (live u um) ((of_decide_eq_true e).trans atX.symm))
    · intro h
      have eq := List.eq_of_mem_singleton h
      subst i
      exact ⟨um,decide_eq_true atX⟩
  have sum := (sub.map (tipCount T)).sum_nat
  rw [DegreeLedger.sum_filter_as_weight] at sum
  change ((X.weightBill f).map (fun row => if row.1=x then row.2 else 0)).sum=_
  unfold weightBill
  rw [List.map_map]
  simpa only [Function.comp_def,decide_eq_true_eq,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,S] using sum

/-- New core incidences at a Q position have the actual original
assigned site's weight multiplied by the same degree ratio as the
paper, no worst-case full load multiplier per guest. -/
theorem debit_panel_site (outside : f.image X.outside∉Q)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q) (hw : ∀ u∈donorSites X.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) (x : Fin w) (xq : x∈Q) :
    n*(targetsInto (f.payment (fun _ => true)) W x).length≤
      100*b*forestLoad (X.weightBill f) x := by
  have trim : (targetsInto (f.payment (fun _ => true)) W x).length ≤
      (debitTargets (f.payment (fun _ => true)) x).length := List.length_filter_le _ _
  by_cases on : x∈(finalLive X.fixed X.steps).map f.image
  · obtain ⟨u,uu,atX⟩ := List.mem_map.mp on
    have cost := f.payment_debit_charge (fun _ => true) uu atX
    have um := (X.source_on_panel f outside g₀ g₁ hq hw apart).mem_iff.mp
      (List.mem_filter.mpr ⟨uu,decide_eq_true (atX.symm ▸ xq)⟩)
    rw [X.weight_at f x u um atX]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans trim (Nat.le_trans cost (X.prefix_degree_le u))))
      (X.main.threshold u um).2.2
  · have zero := f.payment_debit_zero (fun _ => true)
      (fun u hm e => on (List.mem_map.mpr ⟨u,hm,e⟩))
    change debitTargets (f.payment (fun _ => true)) x=[] at zero
    rw [zero] at trim
    have empty : (targetsInto (f.payment (fun _ => true)) W x).length=0 := by
      simp only [List.length_nil] at trim
      omega
    simp [empty]

theorem foreign_outside_untouched
    (out x : Fin w) (own : f.image X.outside=out) (ne : x≠out) (xc : x∈C)
    (apart : ∀ y∈C,y∉Q) (outsideW : ∀ y∈W,y∉Q++C)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q) (hw : ∀ u∈donorSites X.steps,f.image u∈W) :
    debitTargets (f.payment (fun _ => true)) x=[] := by
  apply f.payment_debit_zero
  intro u hu ux
  rcases X.main_or_donor u hu with main|donor
  · rcases List.mem_append.mp main with fixed|centers
    · change u∈[X.outside,X.main.g₀,X.main.g₁] at fixed
      rcases List.mem_cons.mp fixed with rfl|fixed
      · exact ne (ux.symm.trans own)
      · rcases List.mem_cons.mp fixed with rfl|r
        · exact apart x xc (ux ▸ g₀)
        · rw [List.eq_of_mem_singleton r] at ux
          exact apart x xc (ux ▸ g₁)
    · exact apart x xc (ux ▸ hq u centers)
  · exact outsideW _ (hw u donor) (List.mem_append_right _ (ux.symm ▸ xc))

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
