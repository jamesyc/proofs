module
public import BHPT.SmallCoreHeavySource
public import BHPT.SmallCoreBlockClassCode

@[expose] public section

/-! Compile the original concentrated block's same-class profile into
the native one-pool source. Rank and site IDs are never re-chosen. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory DiffuseOwner
open DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {n Q T R r : Nat} {δ : Rat}

structure ClassData (F : Family b) (n R r : Nat) where
  count : ∀ i,(heavyList (F i) (BlockClass.theta R) n).length=r
  sizeKey : Int
  sameSize : ∀ i,sizeClass F (precision R) n i=sizeKey
  sameRank : ∀ i a j,
    Raw.rankClass F (BlockClass.theta R) n r count i j=
      Raw.rankClass F (BlockClass.theta R) n r count a j
  concentrated : ∀ i,∃ u∈(F i).coreLabels,precision R*(n:Rat)<(tipCount (F i) u:Rat)
  minimum : ∀ i,(n:Rat)/2≤((F i).size:Rat)
  maximum : ∀ i,(F i).size≤2*n

namespace ClassData
variable (D : ClassData F n R r) (P : BlockParameters b n Q T R δ)

abbrev heavyRoster : Roster F r := rawRoster F (BlockClass.theta R) n r D.count

noncomputable abbrev initial (size : 2^r≤b) : State F := D.heavyRoster.initial size

include D in
theorem mean_lower (b0 : 0<b) : (n:Rat)/2≤exactMean F :=
  exactMean_ge F b0 _ D.minimum

include P in
theorem rho_le (c : Rat) (small : SampleSchedule.sampleAlpha/1000000≤c) : precision R≤c :=
  Rat.le_trans P.small small

include P in
theorem theta_le_rho : BlockClass.theta R≤precision R := by
  have l := Rat.mul_le_mul_of_nonneg_left (rho_le P 1 (by decide +kernel))
     (Rat.le_of_lt (precision_pos P.big))
  rw [Rat.mul_one] at l
  exact l

include D in
theorem enough (n4 : 4≤n) (i : Fin b) : 2≤(F i).size := by
  have four : (4:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr n4
  have m := D.minimum i
  apply Rat.natCast_le_natCast.mp
  grind

include D P in
theorem near_mean (b0 : 0<b) (n0 : 0<n) :
    ∀ i, exactMean F-precision R*(n:Rat)≤((F i).size:Rat) ∧
      ((F i).size:Rat)≤exactMean F+precision R*(n:Rat) :=
  size_near_exactMean F (precision R) n b0
    (Rat.mul_pos (precision_pos P.big) (Rat.natCast_pos.mpr n0)) D.sizeKey D.sameSize

include D in
theorem rank_cap (n0 : 0<n) (R0 : 0<R) (i : Fin b) (enough : 2≤(F i).size) :
    r≤2*R^2 := by
  have q := Raw.heavy_count_bound F (BlockClass.theta R) n r D.count i n0
    (BlockClass.theta_pos R0) enough (D.maximum i)
  have cancel : (2:Rat)/BlockClass.theta R=((2*R^2:Nat):Rat) := by
    rw [BlockClass.theta_inverse,Rat.div_def,Rat.inv_inv,Rat.natCast_mul]
    rfl
  rw [cancel] at q
  exact Rat.natCast_le_natCast.mp q

/-- Build the concrete source on the actual heavy roster. All later
role tests operate from the same pre-seeded state. -/
noncomputable def toSource (size : 2^r≤b) (cores : ∀ i,(F i).coreCount≤T) : Source F T R := by
  have width := P.bounds.2.1
  unfold ownerCutoff at width
  have wide : 6000≤b := by omega
  have n4 := P.bounds.2.2.2.2
  have n0 : 0<n := by omega
  have mean := D.mean_lower (by omega)
  have t0 : 0<exactMean F := by
    have q := Rat.natCast_pos.mpr n0
    grind
  have rough : precision R*(n:Rat)≤2*precision R*exactMean F := by
    have q := Rat.mul_le_mul_of_nonneg_left mean (Rat.le_of_lt (precision_pos P.big))
    grind
  have rcap := D.rank_cap n0 (by have p:=P.big;omega)
    ⟨0,by omega⟩ (D.enough n4 ⟨0,by omega⟩)
  refine {
    seed := D.initial size
    fixed := fun i u present => (Raw.initial_live_core F (BlockClass.theta R) n r D.count size i u present).1
    charged := fun e em => (D.heavyRoster.initial_edge_iff size e).mp em
    paid := D.heavyRoster.initial_reserved size
    unique := D.heavyRoster.initial_distinct_original size
    directed := D.heavyRoster.initial_nonreciprocal size
    homes := ?_
    roles := ?_
    users := ?_
    t0 := t0
    big := P.big
    small := P.small
    T0 := P.positive
    wide := wide
    micro := ?_
    size := D.enough n4
    upper := ?_
    cores := cores
    light := ?_ }
  · intro i
    obtain ⟨pos,_⟩ := Raw.primary_greater F (BlockClass.theta R) n r D.count i
      (precision R) (theta_le_rho P) (D.concentrated i)
    exact ⟨D.heavyRoster.site i ⟨0,pos⟩,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩
  · intro i
    simpa [initial,Heavy.Roster.selected,rawRoster] using rcap
  · intro x
    simpa only [initial,Raw.initial_users_exact] using rcap
  · have a := P.micro (0:Fin 21)
    exact Nat.le_trans a (MaskCoins.GlobalPools.CyclicCells.cell_upper _ _)
  · intro i
    have bound := (D.near_mean P (by omega) n0 i).2
    have q := Rat.mul_le_mul_of_nonneg_left (rho_le P ((1:Rat)/200) (by decide +kernel))
      (Rat.le_of_lt t0)
    grind
  · intro i u core miss
    have small := Raw.not_selected_small F (BlockClass.theta R) n r D.count i u core miss
    exact Rat.le_trans (Rat.le_of_lt small)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (theta_le_rho P) Rat.natCast_nonneg) rough)

@[simp] theorem toSource_seed (size : 2^r≤b) (cores : ∀ i,(F i).coreCount≤T) :
    (D.toSource P size cores).seed=D.initial size := rfl

end ClassData
end BHPT.SmallCore.Heavy
