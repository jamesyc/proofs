module
public import BHPT.SmallCoreUnrestrictedHighFront
public import BHPT.SmallCoreSpecialSplice

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem special_footprint_fringe {v : Nat} {live : List (Fin v)}
    {f : Fin v→Fin (m+1+p)} (tag : Z.EarlyFootprint live f) :
    ∀ x∈live,f x∈Z.fringeLabels := by
  have fromDonor : Z.donorLabels⊆Z.fringeLabels :=
    fun {_} h => (Hall.mem_without.mp (Z.donor_sub_outer h)).1
  intro x xm
  cases tag with
  | dedicatedOnly emb => exact fromDonor (Z.dedicated_sub_donors (emb x xm))
  | outer emb =>
    have both := Z.exceptional_palette_partition
    rcases List.mem_append.mp (emb x xm) with h|h
    · exact both.mem_iff.mp (List.mem_append_right _ (List.mem_append_right _ h))
    · exact fromDonor (Z.rest_sub_donors h)
  | paired a am r eq emb =>
    by_cases same : x=r
    · rw [same,eq]
      exact Z.primary_sub_fringe (List.mem_map.mpr ⟨a,am,rfl⟩)
    · exact fromDonor (Z.rest_sub_donors (emb x xm same))
  | partner a am r eq emb =>
    by_cases same : x=r
    · rw [same,eq]
      exact Z.primary_sub_fringe (List.mem_map.mpr ⟨a,am,rfl⟩)
    · exact fromDonor (Z.dedicated_sub_donors (emb x xm same))

theorem payment_fringe {v : Nat} {A : Graph v} {B : Graph (m+1+p)} {live : List (Fin v)}
    (f : PartialEmbedding A B live) (own : Edge v→Bool)
    (fringe : ∀ x∈live,f.image x∈Z.fringeLabels)
    {e : Edge (m+1+p)} (em : e∈f.payment own) :
    e.low∈Z.fringeLabels ∧ e.high∈Z.fringeLabels := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp em
  have h := PartialEmbedding.mem_ownedSource.mp s.property
  have x := fringe s.val.low h.2.1
  have y := fringe s.val.high h.2.2.1
  rcases f.transport_ends s with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨a.symm ▸ x,b.symm ▸ y⟩
  · exact ⟨b.symm ▸ y,a.symm ▸ x⟩

theorem EarlyRun.fringe_payments {H : Graph (m+1+p)} {base new}
    (run : Z.EarlyRun H base new) :
    ∀ e∈new,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels := by
  induction run with
  | nil => intro e em; exact False.elim (List.not_mem_nil em)
  | add _ _ _ loc own tag ih =>
    intro e em
    rcases List.mem_append.mp em with old|added
    · exact ih _ old
    · exact Z.payment_fringe loc own (Z.special_footprint_fringe tag) added

noncomputable def fringeInternalDebits :=
  Z.internalDebits.filter (fun e => decide (Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels))

theorem fringe_internal_sub : Z.fringeInternalDebits⊆Z.internalDebits :=
  fun {_} h => (List.mem_filter.mp h).1

theorem early_fringe_nodup {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) :
    (Z.fringeInternalDebits++E).Nodup := by
  have all := List.nodup_append.mp (run.disjoint Z Z.internal_debits_nodup)
  refine List.nodup_append.mpr ⟨all.1.filter _,all.2.1,?_⟩
  intro x xm y ym eq
  exact all.2.2 x (Z.fringe_internal_sub xm) y ym eq

theorem early_fringe_support {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) :
    ∀ e∈Z.fringeInternalDebits++E,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels := by
  intro e em
  rcases List.mem_append.mp em with a|b
  · exact of_decide_eq_true (List.mem_filter.mp a).2
  · exact run.fringe_payments Z e b

end BHPT.SmallCore.Regular.Layout
