module
public import BHPT.SmallCoreGiantFringeBase

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {J : Family k} {cut : Nat} {pivot : (i : Fin k)→Option (Fin (J i).order)}
  {roots : (i : Fin k)→Fin (J i).order}
  (Q : HighPivotPlacement J cut pivot roots Z.highDonor₀ Z.highDonor₁)
  (fallback : Fin (m+1+p))

noncomputable def fixedSeedBill (i : Fin k) : List (Edge (m+1+p)) :=
  (Z.completeHighSeed Q fallback i).seedEdges

noncomputable def giantSeedDebits (ids : List (Fin k)) : List (Edge (m+1+p)) :=
  ids.flatMap (Z.fixedSeedBill Q fallback)

theorem fixed_seed_owner {i j : Fin k} {e : Edge (m+1+p)}
    (hi : e∈Z.fixedSeedBill Q fallback i) (hj : e∈Z.fixedSeedBill Q fallback j) :
    i=j := by
  obtain ⟨a,_,eq₁⟩ := List.mem_map.mp hi
  obtain ⟨b,_,eq₂⟩ := List.mem_map.mp hj
  have hiFree : ∀ x∈Z.highDonor₀,∀ y∈Z.highDonor₁,Z.hostGraph.Adj x y :=
    fun x hx _ hy => Graph.adj_complete.mpr (fun eq => Z.high_donors_apart x hx (eq.symm ▸ hy))
  have pivotFree : ∀ i x,pivot i=some x→∀ y∈Z.highLabels,Z.hostGraph.Adj (Q.bin i) y :=
    fun i x h _ hy => Graph.adj_complete.mpr (fun eq => Q.separate i x h (eq.symm ▸ hy))
  have eq : Q.seedPaid fallback hiFree pivotFree i a=Q.seedPaid fallback hiFree pivotFree j b :=
    eq₁.trans eq₂.symm
  exact congrArg Sigma.fst (Q.seed_paid_injective fallback hiFree pivotFree a b eq)

theorem giant_seed_debits_nodup (ids : List (Fin k)) (nd : ids.Nodup) :
    (Z.giantSeedDebits Q fallback ids).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => (Z.completeHighSeed Q fallback i).payment_nodup _,?_⟩
  exact nd.imp (fun ne e em f fm eq => ne (Z.fixed_seed_owner Q fallback em (eq.symm ▸ fm)))

theorem fixed_seed_debit_available {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (bin : ∀ i u,pivot i=some u→∃ x∈excluded F m D,Q.bin i=activeHost p x)
    (i : Fin k) :
    Z.fixedSeedBill Q fallback i⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges := by
  have h : ∀ x∈Z.highDonor₀,∀ y∈Z.highDonor₁,
      (debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y :=
    fun _ hx _ hy => run.high_high_free Z hx hy
  have q : ∀ i u,pivot i=some u→∀ y∈Z.highLabels,
      (debitForest Z.hostGraph (Z.internalDebits++E)).Adj (Q.bin i) y := by
    intro i u hu y ym
    obtain ⟨j,jm,eq⟩ := bin i u hu
    rw [eq]
    exact run.pivot_high_free Z jm ym
  intro e em
  exact (Q.seedEmbedding _ fallback i h q).payment_available _ em

theorem fixed_seed_debit_fringe
    (bin : ∀ i u,pivot i=some u→∃ x∈excluded F m D,Q.bin i=activeHost p x)
    (i : Fin k) :
    ∀ e∈Z.fixedSeedBill Q fallback i,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels := by
  have highIn : Z.highLabels⊆Z.fringeLabels := fun {_} ym =>
    (Hall.mem_without.mp (Z.donor_sub_outer
      ((List.mem_append.mp ym).elim (fun v => Z.donor0_sub v) (fun v => Z.donor1_sub v)))).1
  have pivotIn : ∀ j u,pivot j=some u→Q.bin j∈Z.fringeLabels := by
    intro j u hu
    obtain ⟨l,lm,eq⟩ := bin j u hu
    exact eq ▸ Z.primary_sub_fringe (List.mem_map.mpr ⟨l,lm,rfl⟩)
  intro e em
  exact Z.payment_fringe (Z.completeHighSeed Q fallback i) _
    (fun _ vm => Q.seed_image_fringe fallback Z.fringeLabels pivotIn highIn vm) em

noncomputable def giantFringeBase (E : List (Edge (m+1+p))) (ids : List (Fin k)) :
    List (Edge (m+1+p)) :=
  Z.fringeInternalDebits++E++Z.giantSeedDebits Q fallback ids

theorem giant_fringe_base_nodup {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (bin : ∀ i u,pivot i=some u→∃ x∈excluded F m D,Q.bin i=activeHost p x)
    (ids : List (Fin k)) (nd : ids.Nodup) :
    (Z.giantFringeBase Q fallback E ids).Nodup := by
  refine List.nodup_append.mpr ⟨Z.early_fringe_nodup run,Z.giant_seed_debits_nodup Q fallback ids nd,?_⟩
  intro e em f fm eq
  obtain ⟨i,_,pm⟩ := List.mem_flatMap.mp fm
  have free := (mem_debitForest.mp (Z.fixed_seed_debit_available Q fallback run bin i pm)).2
  rcases List.mem_append.mp em with old|new
  · exact free (List.mem_append_left _ (Z.fringe_internal_sub (eq ▸ old)))
  · exact free (List.mem_append_right _ (eq ▸ new))

theorem giant_fringe_base_ends {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (bin : ∀ i u,pivot i=some u→∃ x∈excluded F m D,Q.bin i=activeHost p x)
    (ids : List (Fin k)) :
    ∀ e∈Z.giantFringeBase Q fallback E ids,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels := by
  intro e em
  rcases List.mem_append.mp em with a|b
  · exact Z.early_fringe_support run e a
  · obtain ⟨i,_,pm⟩ := List.mem_flatMap.mp b
    exact Z.fixed_seed_debit_fringe Q fallback bin i e pm

theorem giant_fringe_base_deferred {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (bin : ∀ i u,pivot i=some u→∃ x∈excluded F m D,Q.bin i=activeHost p x)
    (ids : List (Fin k)) {i : Fin k} (ordinary : i∉ids) {e : Edge (m+1+p)}
    (em : e∈Z.fixedSeedBill Q fallback i) :
    e∉Z.giantFringeBase Q fallback E ids := by
  have free := (mem_debitForest.mp (Z.fixed_seed_debit_available Q fallback run bin i em)).2
  intro paid
  rcases List.mem_append.mp paid with old|old
  · rcases List.mem_append.mp old with f|a
    · exact free (List.mem_append_left _ (Z.fringe_internal_sub f))
    · exact free (List.mem_append_right _ a)
  · obtain ⟨j,jm,s⟩ := List.mem_flatMap.mp old
    exact ordinary (Z.fixed_seed_owner Q fallback s em ▸ jm)

end BHPT.SmallCore.Regular.Layout
