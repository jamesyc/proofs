module
public import BHPT.SmallCoreExceptionalDonorMeters
public import BHPT.SmallCoreSpreadChildren
public import BHPT.AtomDecompBudget

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.DonorMeters
open Assisted DiffuseOwner ExceptionalSpread Regular.Layout.SpreadMarch Classical
variable {w : Nat} {T : Tree} {G : Graph w} {live : List (Fin T.order)}

/-- Count all original selected and auxiliary core neighbors, even
an auxiliary neighbor already installed before the donor move. -/
noncomputable def incidenceCost (T : Tree) (sites : List (Fin T.order)) (u : Fin T.order) : Nat :=
  (sites.filter (fun x => decide (T.coreGraph.Adj u x))).length

theorem incidenceCost_le (sites : List (Fin T.order)) (u : Fin T.order) :
    incidenceCost T sites u≤sites.length := List.length_filter_le _ _

private theorem count_as_mass (L : List α) (f : α→Bool) :
    (L.filter f).length=mass L (fun a=>if f a then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : f a <;> simp [h,mass] at ih ⊢ <;> omega

theorem original_incidence_mass (C L : List (Fin T.order)) (cn : C.Nodup) :
    mass C (incidenceCost T L)≤mass L T.coreGraph.degree := by
  have count (u : Fin T.order) : incidenceCost T L u=mass L (fun x=>if T.coreGraph.Adj u x then 1 else 0) := by
    simpa only [incidenceCost,decide_eq_true_eq] using count_as_mass L (fun x=>decide (T.coreGraph.Adj u x))
  have e := List.map_congr_left (l:=C) (fun u _ => count u)
  simp only [mass] at e
  change (C.map (incidenceCost T L)).sum≤_
  rw [e]
  change mass C (fun u=>mass L (fun x=>if T.coreGraph.Adj u x then 1 else 0))≤_
  rw [mass_exchange]
  apply DegreeLedger.sum_map_le
  intro x _
  have c := count_as_mass C (fun u=>decide (T.coreGraph.Adj u x))
  simp only [decide_eq_true_eq] at c
  rw [←c]
  exact AtomPrep.Decomp.neighbors_le_degree T.coreGraph x _ (cn.filter _)
    (fun y ym => T.coreGraph.adj_symm (of_decide_eq_true (List.mem_filter.mp ym).2))

noncomputable def originalDonors (f : PartialEmbedding T.graph G live) (W : List (Fin w))
    (root : Fin T.order) (selected aux spread : List (Fin T.order)) : DonorMeters w :=
  ⟨prepay f W (incidenceCost T (selected++aux)),prepay f W (childFee T root selected),
    prepay f W (childFee T root spread)⟩

theorem original_donor_totals (f : PartialEmbedding T.graph G live) (W : List (Fin w))
    (root : Fin T.order) (selected aux spread : List (Fin T.order)) (ln : live.Nodup)
    (sn : selected.Nodup) (pn : spread.Nodup) :
    let B := originalDonors f W root selected aux spread
    mass B.incidences Prod.snd≤mass (selected++aux) T.coreGraph.degree ∧
    mass B.selectedChildren Prod.snd≤mass selected (tipCount T) ∧
    mass B.spreadChildren Prod.snd≤mass spread (tipCount T) := by
  refine ⟨?_,prepay_mass f W ln root selected sn,prepay_mass f W ln root spread pn⟩
  change mass (prepay f W (incidenceCost T (selected++aux))) Prod.snd≤_
  rw [prepay,bill_sum]
  exact original_incidence_mass _ _ (ln.filter _)


/-- Batch accounting of an actual guest does not relax the pointwise
rules. Here the donor image is injective within this original guest. -/
theorem prepay_caps (f : PartialEmbedding T.graph G live) (W : List (Fin w))
    (ln : live.Nodup) (bill : List (Fin w×Nat)) (cost : Fin T.order→Nat)
    (threshold bump : Nat) (prior : ∀ y,forestLoad bill y≤threshold+bump)
    (small : ∀ u∈live,f.image u∈W→cost u≤bump)
    (avoid : ∀ u∈live,f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (prepay f W cost++bill) y≤threshold+bump := by
  intro y
  let K := live.filter (fun u=>decide (f.image u∈W))
  have core (u) (hm : u∈K) := (List.mem_filter.mp hm).1
  have palace (u) (hm : u∈K) : f.image u∈W := of_decide_eq_true (List.mem_filter.mp hm).2
  have linj : (K.map f.image).Nodup := by
    apply List.pairwise_map.mpr
    apply (ln.filter _).imp_of_mem
    intro u v um vm diff eq
    exact diff (f.injectiveOn (core _ um) (core _ vm) eq)
  have each := bill_single_cap K f.image cost linj bump (fun u h=>small u (core _ h) (palace _ h)) y
  change mass (prepay f W cost++bill) (fun row => if row.1=y then row.2 else 0)≤_
  rw [mass_append_exact]
  change forestLoad (prepay f W cost) y+forestLoad bill y≤_
  by_cases hit : y∈K.map f.image
  · obtain ⟨u,um,eq⟩ := List.mem_map.mp hit
    have no := avoid u (core _ um) (palace _ um)
    have lt : forestLoad bill y<threshold := by
      apply Nat.lt_of_not_ge
      intro h
      exact no (eq.symm ▸ List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
    change forestLoad (prepay f W cost) y≤bump at each
    omega
  · have zero : forestLoad (prepay f W cost) y=0 := by
      unfold forestLoad prepay mass
      rw [List.map_map]
      change ((K.map (fun u => if f.image u=y then cost u else 0))).sum=0
      rw [List.map_congr_left (g:=fun _ => (0:Nat))]
      · simpa only [mass,Nat.zero_mul] using (mass_const K 0)
      · exact fun u hm => ite_eq_right (fun eq => hit (List.mem_map.mpr ⟨u,hm,eq⟩))
    rw [zero,Nat.zero_add]
    exact prior y

def append (C B : DonorMeters w) : DonorMeters w :=
  ⟨C.incidences++B.incidences,C.selectedChildren++B.selectedChildren,C.spreadChildren++B.spreadChildren⟩

theorem record_original (B : DonorMeters w) (f : PartialEmbedding T.graph G live) (W : List (Fin w))
    (root : Fin T.order) (selected aux spread : List (Fin T.order)) (ln : live.Nodup)
    {m p : Nat} (ok : B.Caps m p)
    (iSmall : ∀ u∈live,f.image u∈W→incidenceCost T (selected++aux) u≤m/10000000000)
    (sSmall : ∀ u∈live,f.image u∈W→childFee T root selected u≤10009*m)
    (aSmall : ∀ u∈live,f.image u∈W→childFee T root spread u≤101*p)
    (off : ∀ u∈live,f.image u∈W→f.image u∉B.ban m p) :
    ((originalDonors f W root selected aux spread).append B).Caps m p := by
  refine ⟨prepay_caps f W ln _ _ _ _ ok.degree iSmall ?_,
    prepay_caps f W ln _ _ _ _ ok.selected sSmall ?_,?_⟩
  · intro u um uw bad
    exact off u um uw (List.mem_append_left _ (List.mem_append_left _ bad))
  · intro u um uw bad
    exact off u um uw (List.mem_append_left _ (List.mem_append_right _ bad))
  · by_cases pp : p=0
    · subst p
      intro y
      have l := ok.spread y
      change mass (prepay f W (childFee T root spread)++B.spreadChildren)
        (fun row => if row.1=y then row.2 else 0)≤_
      rw [mass_append_exact]
      have z : forestLoad (prepay f W (childFee T root spread)) y=0 := by
        unfold forestLoad prepay mass
        rw [List.map_map]
        change ((live.filter (fun u=>decide (f.image u∈W))).map
          (fun u => if f.image u=y then childFee T root spread u else 0)).sum=0
        rw [List.map_congr_left (g:=fun _ => (0:Nat))]
        · simpa only [mass,Nat.zero_mul] using (mass_const (live.filter (fun u=>decide (f.image u∈W))) 0)
        · intro u um
          have h := aSmall u (List.mem_filter.mp um).1 (of_decide_eq_true (List.mem_filter.mp um).2)
          have h' : childFee T root spread u=0 := by omega
          simp [h']
      change forestLoad (prepay f W (childFee T root spread)) y+forestLoad B.spreadChildren y≤_
      rw [z,Nat.zero_add]
      exact l
    · refine prepay_caps f W ln _ _ _ _ ok.spread aSmall ?_
      intro u um uw bad
      exact off u um uw (List.mem_append_right _ (by simpa [pp] using bad))

end BHPT.SmallCore.ExceptionalSelected.DonorMeters
