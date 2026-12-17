module
public import BHPT.SmallCoreTinyTiltFamily

@[expose] public section

/-! The post-sample walk uses the same physical mask/cells and host
choice extension. Its guarded zero-mass sites need only the .95
palette; true ordinary rows retain the stronger .99 palette. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide MaskCoins.GlobalPools
open MaskCoins.GlobalPools.CyclicCells PaperPressure LoadCaps
open Chronology (Ledger Task ready options next)
variable {F : Family b} {r : Nat}

def postLayout (b : Nat) (large : 462≤b) (mask : Fin b→Fin b→Bool) :
    SampleFactorial.PoolLayout b 21 :=
  ⟨label,fun j => sampleDenom ((95:Rat)/99*sigma) (cellSize b j),
   fun j => sample_denom_positive _ (by decide +kernel) _ (cell_pos b large j),mask⟩

theorem post_floor (large : 462≤b) (mask : Fin b→Fin b→Bool) (j : Fin 21) :
    (95:Rat)/100*sigma*(cellSize b j:Rat)≤((postLayout b large mask).minDenom j:Rat) := by
  have h := sample_denom_true ((95:Rat)/99*sigma) (by decide +kernel) (cellSize b j)
  change _≤(sampleDenom ((95:Rat)/99*sigma) (cellSize b j):Rat)
  grind

theorem post_fits (large : 462≤b) (mask : Fin b→Fin b→Bool) (j : Fin 21) (u : Nat)
    (enough : (95:Rat)/100*sigma*(cellSize b j:Rat)≤(u:Rat)) :
    (postLayout b large mask).minDenom j≤u := by
  apply sample_denom_fits
  grind

theorem same_options (large : 462≤b) (mask : Fin b→Fin b→Bool) (mode : Mode b)
    (S : Ledger F r) (t : Task F 21 r) :
    options (postLayout b large mask) mode S t=options (layout b large mask) mode S t :=
  rfl

theorem same_update (large : 462≤b) (mask : Fin b→Fin b→Bool) (mode : Mode b)
    (S : Ledger F r) (t : Task F 21 r) (p : ready (postLayout b large mask) mode S t)
    (q : ready (layout b large mask) mode S t)
    (a : {x // x∈options (postLayout b large mask) mode S t}) :
    next (postLayout b large mask) mode S t p a=
      next (layout b large mask) mode S t q ⟨a.val,by exact a.property⟩ :=
  rfl

theorem post_pool_exact (large : 462≤b) (mask : Fin b→Fin b→Bool) (j : Fin 21) :
    (postLayout b large mask).poolSize j=cellSize b j :=
  pool_exact large mask j

theorem base_count (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (t : Task F 21 r) :
    ((t.base (postLayout b large mask)).length:Rat)=
      MaskGram.rowCount ((pool b large W t.read.pool).localMask mask) t.read.guest := by
  have h := real_hit_count large mask t.read.guest t.read.pool
    (List.finRange b) (List.nodup_finRange _)
  have e : localSet t.read.pool (List.finRange b)=List.finRange (cellSize b t.read.pool) := by
    unfold localSet
    exact List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _))
  rw [e] at h
  exact h

theorem local_offer_lengths (large : 462≤b) (mask : Fin b→Fin b→Bool) (mode : Mode b)
    (S : Ledger F r) (t : Task F 21 r) :
    (localSet t.read.pool (options (postLayout b large mask) mode S t)).length=
      (options (postLayout b large mask) mode S t).length := by
  let P := postLayout b large mask
  let A := options P mode S t
  have keep (x : Fin b) (xm : x∈A) : label x=t.read.pool := by
    have h := Chronology.option_in_mask P mode S t x xm
    simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have e : A.filter (fun x => decide (label x=t.read.pool))=A :=
    List.filter_eq_self.mpr (fun x xm => decide_eq_true (keep x xm))
  have h := (localSet_image t.read.pool A (Chronology.options_nodup P mode S t)).length_eq
  rw [List.length_map,e] at h
  exact h

theorem local_offer_inside (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (mode : Mode b) (S : Ledger F r) (t : Task F 21 r)
    (u : Fin (cellSize b t.read.pool))
    (yes : u∈localSet t.read.pool (options (postLayout b large mask) mode S t)) :
    (pool b large W t.read.pool).localMask mask t.read.guest u=true := by
  have m := Chronology.option_in_mask (postLayout b large mask) mode S t _ ((localSet_iff _ _ _).mp yes)
  simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true,decide_eq_true_eq] at m
  exact m.2

theorem local_offer_mass (A : TiltFamily b) (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (mode : Mode b) (S : Ledger F r) (t : Task F 21 r) :
    rowMass (options (postLayout b large mask) mode S t) A.weight=
      rowMass (localSet t.read.pool (options (postLayout b large mask) mode S t)) (A t.read.pool).weight := by
  let P := postLayout b large mask
  let L := options P mode S t
  have keep (x : Fin b) (xm : x∈L) : label x=t.read.pool := by
    have h := Chronology.option_in_mask P mode S t x xm
    simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have e : L.filter (fun x => decide (label x=t.read.pool))=L :=
    List.filter_eq_self.mpr (fun x xm => decide_eq_true (keep x xm))
  have h := rowMass_perm (localSet_image t.read.pool L (Chronology.options_nodup P mode S t)) A.weight
  rw [rowMass_map,e] at h
  rw [←h]
  exact rowMass_congr _ _ _ (fun x _ => A.weight_local t.read.pool x)

theorem local_base_count (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (t : Task F 21 r) :
    ((List.finRange (cellSize b t.read.pool)).filter ((pool b large W t.read.pool).localMask mask t.read.guest)).length=
      (t.base (postLayout b large mask)).length := by
  have h := base_count large mask W t
  apply Rat.natCast_inj.mp
  unfold MaskGram.rowCount at h
  have equal : rowMass (List.finRange (cellSize b t.read.pool))
      (MaskGram.bit ((pool b large W t.read.pool).localMask mask) t.read.guest)=
      (((List.finRange (cellSize b t.read.pool)).filter
        ((pool b large W t.read.pool).localMask mask t.read.guest)).length:Rat) := by
    let f : Fin (cellSize b t.read.pool)→Bool := fun x => mask t.read.guest (location b t.read.pool x)
    change rowMass (List.finRange (cellSize b t.read.pool)) (fun x => if f x then (1:Rat) else 0)=
      (((List.finRange (cellSize b t.read.pool)).filter f).length:Rat)
    rw [←rowMass_filter,rowMass_const,Rat.one_mul]
  exact equal ▸ h.symm

theorem native_plate_bounds (A : TiltFamily b) (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (W : Fin 21→WeightBook b) (mode : Mode b) (S : Ledger F r) (t : Task F 21 r)
    (α : Rat) (fee : Nat)
    (few : (t.base (postLayout b large mask)).length≤(options (postLayout b large mask) mode S t).length+fee)
    (cost : (2:Rat)*(fee:Rat)≤α*(cellSize b t.read.pool:Rat))
    (count : (99:Rat)/100*sigma*(cellSize b t.read.pool:Rat)≤
      ((options (postLayout b large mask) mode S t).length:Rat)) :
    (95:Rat)/100*sigma*(cellSize b t.read.pool:Rat)≤
      rowMass (options (postLayout b large mask) mode S t) A.weight ∧
    (A.goodFlag large W mask α t.read.pool t.read.guest=true→
      (sigma-2*α)*(cellSize b t.read.pool:Rat)≤rowMass (options (postLayout b large mask) mode S t) A.weight ∧
        rowMass (options (postLayout b large mask) mode S t) A.weight≤(sigma+2*α)*(cellSize b t.read.pool:Rat)) := by
  let X := localSet t.read.pool (options (postLayout b large mask) mode S t)
  let q := cellSize b t.read.pool
  have hx : rowMass (options (postLayout b large mask) mode S t) A.weight=rowMass X (A t.read.pool).weight :=
    local_offer_mass A large mask mode S t
  rw [hx]
  have sz : X.length=(options (postLayout b large mask) mode S t).length :=
    local_offer_lengths large mask mode S t
  constructor
  · exact (A t.read.pool).all_row sigma sigma_unit.1 X (by rwa [sz])
  · intro good
    have g := A.good_flag large W mask α t.read.pool t.read.guest good
    have lf : ((List.finRange q).filter ((pool b large W t.read.pool).localMask mask t.read.guest)).length≤X.length+fee := by
      rw [local_base_count,sz]
      exact few
    have two := (A t.read.pool).legal_row sigma α ((pool b large W t.read.pool).localMask mask)
      t.read.guest X (localSet_nodup _ _) (local_offer_inside large mask W mode S t) fee lf cost g.1 g.2
    change (sigma-2*α)*(q:Rat)≤_ ∧ _≤(sigma+2*α)*(q:Rat)
    constructor <;> grind

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
