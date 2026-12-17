module
public import BHPT.SmallCoreAssistedClosedFrames
public import BHPT.SmallCoreExceptionalSpreadSampleBook

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner ExceptionalSpread

variable {T : Tree} {H : Graph w} {live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H live) (W : List (Fin w))

/-- Actual original tip mass at each embedded donor. No charge comes
from guarded labels or the pre-planted original peel root. -/
noncomputable def tipCharge : List (Fin w×Nat) :=
  (T.coreLabels.filter (fun u => decide (f.image u∈W))).map
    fun u => (f.image u,tipCount T u)

/-- The same original donor invoice when one date installs only
a prefix of its core names. Nonlive source vertices never enter this
ledger, even if their unused image function takes a donor value. -/
noncomputable def tipChargeOn : List (Fin w×Nat) :=
  (T.coreLabels.filter (fun u => decide (u∈live ∧ f.image u∈W))).map
    fun u => (f.image u,tipCount T u)

theorem tipChargeOn_exact (covers : T.coreLabels⊆live) : tipChargeOn f W=tipCharge f W := by
  unfold tipChargeOn tipCharge
  congr 1
  apply List.filter_congr
  intro u um
  simp [covers um]

theorem tipCharge_mass (large : 2≤T.size) : mass (tipCharge f W) Prod.snd≤T.size := by
  rw [tipCharge,bill_sum]
  have less : mass (T.coreLabels.filter (fun u => decide (f.image u∈W))) (tipCount T)≤
      mass T.coreLabels (tipCount T) := by
    change ((T.coreLabels.filter (fun u => decide (f.image u∈W))).map (tipCount T)).sum≤_
    rw [DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun u _ => by split <;> omega)
  have sum := tip_partition T large
  omega

theorem tipChargeOn_mass (large : 2≤T.size) : mass (tipChargeOn f W) Prod.snd≤T.size := by
  rw [tipChargeOn,bill_sum]
  have less : mass (T.coreLabels.filter (fun u => decide (u∈live ∧ f.image u∈W))) (tipCount T)≤
      mass T.coreLabels (tipCount T) := by
    change ((T.coreLabels.filter (fun u => decide (u∈live ∧ f.image u∈W))).map (tipCount T)).sum≤_
    rw [DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun u _ => by split <;> omega)
  have sum := tip_partition T large
  omega

/-- A whole original core adds at most one distinct site charge at
each donor. If the prior load is already saturated, no such original
site was chosen there. -/
theorem tipChargeOn_advance (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (prior : ∀ y,forestLoad bill y≤threshold+bump)
    (cap : ∀ u∈T.coreLabels,u∈live→f.image u∈W→tipCount T u≤bump)
    (avoid : ∀ u∈T.coreLabels,u∈live→f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (tipChargeOn f W++bill) y≤threshold+bump := by
  intro y
  let L := T.coreLabels.filter (fun u => decide (u∈live ∧ f.image u∈W))
  have core (u) (hm : u∈L) := (List.mem_filter.mp hm).1
  have active (u) (hm : u∈L) : u∈live := (of_decide_eq_true (List.mem_filter.mp hm).2 : u∈live ∧ f.image u∈W).1
  have palace (u) (hm : u∈L) : f.image u∈W := (of_decide_eq_true (List.mem_filter.mp hm).2 : u∈live ∧ f.image u∈W).2
  have inject : (L.map f.image).Nodup := by
    apply List.pairwise_map.mpr
    have nd : L.Nodup := ((List.nodup_finRange T.order).filter _).filter _
    apply nd.imp_of_mem
    intro u v um vm diff eq
    exact diff (f.injectiveOn (active u um) (active v vm) eq)
  have each := bill_single_cap L f.image (tipCount T) inject bump
    (fun u hm => cap u (core u hm) (active u hm) (palace u hm)) y
  change mass (tipChargeOn f W++bill) (fun row => if row.1=y then row.2 else 0)≤_
  rw [mass_append_exact]
  change forestLoad (tipChargeOn f W) y+forestLoad bill y≤_
  by_cases hit : y∈L.map f.image
  · obtain ⟨u,um,eq⟩ := List.mem_map.mp hit
    have no := avoid u (core u um) (active u um) (palace u um)
    have lt : forestLoad bill y<threshold := by
      apply Nat.lt_of_not_ge
      intro h
      exact no (eq.symm ▸ List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
    change forestLoad (tipChargeOn f W) y≤bump at each
    omega
  · have zero : forestLoad (tipChargeOn f W) y=0 := by
      unfold forestLoad tipChargeOn mass
      rw [List.map_map]
      change ((L.map (fun u => if f.image u=y then tipCount T u else 0))).sum=0
      rw [List.map_congr_left (g:=fun _ => (0:Nat))]
      · simpa only [mass,Nat.zero_mul] using (mass_const L 0)
      · exact fun u hm => ite_eq_right (fun eq => hit (List.mem_map.mpr ⟨u,hm,eq⟩))
    rw [zero,Nat.zero_add]
    exact prior y

/-- A whole original core adds at most one distinct site charge at
each donor. If the prior load is already saturated, no such original
site was chosen there. -/
theorem tipCharge_advance (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (covers : T.coreLabels⊆live)
    (prior : ∀ y,forestLoad bill y≤threshold+bump)
    (cap : ∀ u∈T.coreLabels,f.image u∈W→tipCount T u≤bump)
    (avoid : ∀ u∈T.coreLabels,f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (tipCharge f W++bill) y≤threshold+bump := by
  rw [←tipChargeOn_exact f W covers]
  exact tipChargeOn_advance f W bill threshold bump prior (fun u h _ => cap u h)
    (fun u h _ => avoid u h)

end BHPT.SmallCore.Assisted
