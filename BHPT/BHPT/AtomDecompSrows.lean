module
public import BHPT.AtomDecompPcapture
public import BHPT.AtomDecompRpin
public import BHPT.AtomDecompQmenu

@[expose] public section

/-! Test rows on original sites. Inputs to the three sampling
phases are a reindexing, not extra copies of the guest weights. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Decomp
variable {g K N w v : Nat} {F : Family g} {L : Fin g→Nat}
    {D : AtomDecomposition F K}

abbrev ChargeRow (F : Family g) := (i : Fin g)→Fin (F i).order→Nat

def offHubs (D : AtomDecomposition F K) (b : ChargeRow F) : Prop :=
  ∀ i,∀ x∈(D i).hubs,b i x=0

structure Modest (D : AtomDecomposition F K) (b : ChargeRow F) (m : Nat) : Prop where
  none : D.offHubs b
  row : ∀ i,((D i).anchors.map (b i)).sum≤m

def sitePrice (b : ChargeRow F) (s : FamilyAnchorSite F) := b s.1 s.2

def onSet (b : ChargeRow F) (f : (i : Fin g)→Fin (F i).order→Fin v) (Y : List (Fin v)) :
    ChargeRow F := fun i a => if f i a∈Y then b i a else 0

def mass (D : AtomDecomposition F K) (b : ChargeRow F) :=
  Series (fun i => ((D i).anchors.map (b i)).sum)

def chronNew (D : AtomDecomposition F K) :=
  D.gatherSites (fun i => (D i).newOrder)

theorem chron_all (D : AtomDecomposition F K) : D.allNew D.chronNew :=
  fun _ _ h => D.gather_sites_mem.mpr h

theorem gathered (D : AtomDecomposition F K) (role : (i : Fin g)→List (Fin (F i).order))
    (b : ChargeRow F) :
    ((D.gatherSites role).map (sitePrice b)).sum=
      Series (fun i => ((role i).map (b i)).sum) := by
  rw [Orientation.series_map,gatherSites,Tariff.nested]
  simp only [List.map_map]
  rfl

theorem mass_le {b m} (h : D.Modest b m) : D.mass b≤g*m := by
  rw [mass,Orientation.series_map]
  refine Nat.le_trans (sum_bounded _ _ m (fun i _ => h.row i)) (Nat.le_of_eq ?_)
  rw [List.length_finRange,Nat.mul_comm]

theorem Modest.on_set {b m} (h : D.Modest b m) (f : (i : Fin g)→Fin (F i).order→Fin v)
    (Y : List (Fin v)) : D.Modest (onSet b f Y) m where
  none i x a := by simp [onSet,h.none i x a]
  row i := by
    apply Nat.le_trans _ (h.row i)
    apply DegreeLedger.sum_map_le
    intro z _
    unfold onSet
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem Modest.point {b m} (h : D.Modest b m) (i x) (t : x∈(D i).anchors) : b i x≤m :=
  Nat.le_trans (Tariff.point t (b i)) (h.row i)

theorem source_split {b} (h : D.offHubs b) :
    D.mass b=(D.nonhubSites.map (sitePrice b)).sum+
      ((D.gatherSites (fun i => (D i).hubs.flatMap (D i).pins)).map (sitePrice b)).sum+
      (D.chronNew.map (sitePrice b)).sum := by
  unfold nonhubSites chronNew mass
  rw [D.gathered,D.gathered,D.gathered,Orientation.series_map,Orientation.series_map,
    Orientation.series_map,Orientation.series_map,←Graph.sum_map_add,←Graph.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [AnchorTopology.anchors,AnchorTopology.old,List.map_append,List.sum_append]
  have eq : ((D i).nonhubIDs.map (b i)).sum=((D i).skeleton.map (b i)).sum := by
    rw [AnchorTopology.nonhubIDs,Tariff.filter]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases hm : a∈(D i).hubs
    · simp [hm,h i a hm]
    · simp [hm]
  rw [eq]

noncomputable def tariff (D : AtomDecomposition F K) (p : List Hop) : ChargeRow F :=
  fun i => D.fixedTest i p

theorem tariff_modest (B : D.Costed w N L) (nh : D.NoHubPredecessor)
    (fit : ∀ i,(F i).order≤N) (p : List Hop) :
    D.Modest (D.tariff p) (2^p.length*(6*N)) where
  none i a h := fixed_zero B nh i p a (.inr h)
  row i := by
    apply Nat.le_trans (fixed_mass B i p)
    apply Nat.mul_le_mul_left
    have := fit i
    have q := (F i).order_eq_size_add_one
    omega

theorem modest_short (B : D.Costed w N L) (nh : D.NoHubPredecessor)
    (fit : ∀ i,(F i).order≤N) (p : List Hop) (short : p.length≤2) :
    D.Modest (D.tariff p) (24*N) where
  none := (tariff_modest B nh fit p).none
  row i := by
    apply Nat.le_trans ((tariff_modest B nh fit p).row i)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) short))
      (Nat.le_of_eq (by rw [←Nat.mul_assoc]))

theorem tariff_short_total (B : D.Costed w N L) (nh : D.NoHubPredecessor)
    (fit : ∀ i,(F i).order≤N) (few : g≤2*N) (p : List Hop) (short : p.length≤2) :
    D.mass (D.tariff p)≤48*(N*N) := by
  apply Nat.le_trans (mass_le (modest_short B nh fit p short))
  apply Nat.le_trans (Nat.mul_le_mul_right _ few)
  rw [show 48=2*24 by decide]
  exact Nat.le_of_eq (by ac_rfl)

end BHPT.AtomPrep.AtomDecomposition
