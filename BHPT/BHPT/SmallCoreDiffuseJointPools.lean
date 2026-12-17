module
public import BHPT.SmallCoreDiffuseFactor

@[expose] public section

/-! Allocate the two post-prefix types *simultaneously*. Extending the
ordinary assignment to the other good sites must not disturb the mean
or the per-guest Hall condition; neither argument needs a new draw. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory
open Weighted.Hybrid.TinyTape MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def postGood (i : Fin b) : List (Fin (F i).order) :=
  (A.laterSites i).filter (good (F i) (A.root i) (C.initial.live i)
    (exactMean F/(T:Rat)) ((R:Rat)^4))

noncomputable def otherSites (i : Fin b) : List (Fin (F i).order) :=
  (A.postGood i).filter (fun u => !decide (u∈A.ordinarySites i))

theorem postGood_nd (i : Fin b) : (A.postGood i).Nodup := by
  have h := order_distinct (F i) (A.root i) (C.initial.live i)
  rw [←A.full_order i] at h
  exact (List.nodup_append.mp h).2.1.filter _

theorem good_partition (i : Fin b) :
    (A.ordinarySites i ++ A.otherSites i).Perm (A.postGood i) := by
  let yes (u : Fin (F i).order) := decide (u∈A.ordinarySites i)
  have p : (A.ordinarySites i).Perm ((A.postGood i).filter yes) := by
    apply (List.perm_ext_iff_of_nodup ((order_distinct _ _ _).filter _)
      ((A.postGood_nd i).filter yes)).mpr
    intro u
    constructor
    · intro m
      obtain ⟨om,eq⟩ := List.mem_filter.mp m
      obtain ⟨decl,g⟩ := Bool.and_eq_true_iff.mp eq
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨(A.later_site i u).mpr ⟨om,(of_decide_eq_true decl).2.1⟩,g⟩,decide_eq_true m⟩
    · intro m
      exact of_decide_eq_true (List.mem_filter.mp m).2
  exact (p.append_right _).trans (List.filter_append_perm yes (A.postGood i))

def PoolBound (i : Fin b) (j : Fin 21) (L : List (Fin (F i).order)) : Prop :=
  21*rowMass L (fun u => if ip i u=j then w F i u else 0)≤rowMass L (w F i)+42*ρ*exactMean F

/-- These two conclusions concern a single physical post-sample plan. -/
def JointPools : Prop :=
  (∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean ip j ∧ A.ordinaryMean ip j≤(11:Rat)/10*exactMean F ∧
    ∀ i, (mass (A.ordinarySites i) (fun u => if ip i u=j then tipCount (F i) u else 0):Rat)≤
      (49:Rat)/1000*exactMean F) ∧
  ∀ i j,PoolBound (ρ:=ρ) ip i j (A.ordinarySites i) ∧ PoolBound (ρ:=ρ) ip i j (A.otherSites i)

private theorem other_assignment (t0 : 0<exactMean F) (ρ0 : 0<ρ)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (i : Fin b) :
    ∃ p : Fin (F i).order→Fin 21,∀ j,
      21*rowMass (A.otherSites i) (fun u => if p u=j then w F i u else 0)≤
        rowMass (A.otherSites i) (w F i)+42*ρ*exactMean F := by
  let z := 2*ρ*exactMean F
  let M := z.floor.toNat
  have z0 : 0≤z := Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide +kernel) ρ0) t0)
  have f0 : 0≤z.floor := Rat.le_floor_iff.mpr (by simpa using z0)
  have cap : (M:Rat)≤z := by
    unfold M
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
    exact Rat.floor_le _
  have fit (u : Fin (F i).order) (um : u∈A.otherSites i) : tipCount (F i) u≤M := by
    have m := (List.mem_filter.mp (List.mem_filter.mp um).1).1
    have c := (order_iff _ _ _ _).mp ((A.later_site i u).mp m).1
    have h : (tipCount (F i) u:Int)≤z.floor := Rat.le_floor_iff.mpr (tip _ _ c.1)
    unfold M
    omega
  obtain ⟨p,hp⟩ := original_pool_band (A.otherSites i) ((A.postGood_nd i).filter _)
    (tipCount (F i)) M fit
  refine ⟨p,?_⟩
  intro j
  have le := Rat.natCast_le_natCast.mpr (hp j).2
  push_cast at le
  rw [←rowMass_nat,←rowMass_nat] at le
  have eq : rowMass (A.otherSites i) (fun u => ((if p u=j then tipCount (F i) u else 0):Nat)) =
      rowMass (A.otherSites i) (fun u => if p u=j then w F i u else 0) := by
    apply rowMass_congr
    intro u _
    by_cases yes : p u=j <;> simp [yes,w]
  rw [eq] at le
  unfold z at cap
  unfold w at *
  grind

theorem joint_pools (t0 : 0<exactMean F) (large : 1000000≤b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/1000000)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ p : (i : Fin b)→Fin (F i).order→Fin 21,A.JointPools p := by
  obtain ⟨p,g⟩ := A.ordinary_pools_paid_balanced t0 large T0 coreTiny huge ρ0 ρsmall size upper few tip
  let q := fun i => Classical.choose (A.other_assignment t0 ρ0 tip i)
  let addr (i : Fin b) (u : Fin (F i).order) := if u∈A.ordinarySites i then p i u else q i u
  have cost (i : Fin b) (j : Fin 21) :
      rowMass (A.ordinarySites i) (fun u => if addr i u=j then w F i u else 0)=
      rowMass (A.ordinarySites i) (fun u => if p i u=j then w F i u else 0) := by
    apply rowMass_congr
    intro u um
    simp [addr,um]
  refine ⟨addr,?_,?_⟩
  · intro j
    have μ : A.ordinaryMean addr j=A.ordinaryMean p j :=
      congrArg (fun x : Rat => x/(cellSize b j:Rat))
        (rowMass_congr _ _ _ (fun i _ => cost i j))
    rw [μ]
    refine ⟨(g j).1,(g j).2.1,?_⟩
    intro i
    have eq : mass (A.ordinarySites i) (fun u => if addr i u=j then tipCount (F i) u else 0)=
        mass (A.ordinarySites i) (fun u => if p i u=j then tipCount (F i) u else 0) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u um
      simp [addr,um]
    rw [eq]
    exact ((g j).2.2 i).1
  · intro i j
    constructor
    · unfold PoolBound
      rw [cost]
      exact ((g j).2.2 i).2
    · have eq : rowMass (A.otherSites i) (fun u => if addr i u=j then w F i u else 0)=
          rowMass (A.otherSites i) (fun u => if q i u=j then w F i u else 0) := by
        apply rowMass_congr
        intro u um
        have bad : u∉A.ordinarySites i := by simpa using (List.mem_filter.mp um).2
        simp [addr,bad]
      unfold PoolBound
      rw [eq]
      exact Classical.choose_spec (A.other_assignment t0 ρ0 tip i) j

noncomputable def cellBill (i : Fin b) (j : Fin 21) : Rat :=
  rowMass (A.goodList i) (fun u => if A.pool i u=j then w F i u else 0)+
  rowMass (A.postGood i) (fun u => if ip i u=j then w F i u else 0)

theorem guest_cell_bill (joint : A.JointPools ip)
    (balanced : ∀ i j,PoolBound (ρ:=ρ) A.pool i j (A.goodList i))
    (sizes : ∀ i,2≤(F i).size) (i : Fin b) (j : Fin 21) :
    21*A.cellBill ip i j≤((F i).size:Rat)+126*ρ*exactMean F := by
  let L := A.goodList i++A.postGood i
  have eq : L= (order (F i) (A.root i) (C.initial.live i)).filter
      (good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4)) := by
    rw [←A.full_order i,List.filter_append]
    rfl
  have nd : L.Nodup := eq ▸ (order_distinct _ _ _).filter _
  have sub : L⊆(F i).coreLabels := by
    intro u um
    rw [eq] at um
    exact ((order_iff _ _ _ _).mp (List.mem_filter.mp um).1).1
  have h := SiteInventory.mass_subset nd ((List.nodup_finRange _).filter _) sub (w F i)
    (fun _ _ => Rat.natCast_nonneg)
  change rowMass L (w F i)≤rowMass (F i).coreLabels (fun u => (tipCount (F i) u:Rat)) at h
  rw [rowMass_nat (F i).coreLabels] at h
  have tips := tip_partition (F i) (sizes i)
  have top := Rat.le_trans h (Rat.natCast_le_natCast.mpr
    (show mass (F i).coreLabels (tipCount (F i))≤(F i).size by omega))
  have combined (cost : Fin (F i).order→Rat) :
      rowMass (A.postGood i) cost=rowMass (A.ordinarySites i) cost+rowMass (A.otherSites i) cost := by
    rw [←rowMass_perm (A.good_partition i)]
    simp only [rowMass,List.map_append,List.sum_append]
  have before : rowMass L (w F i)=rowMass (A.goodList i) (w F i)+rowMass (A.postGood i) (w F i) := by
    simp only [L,rowMass,List.map_append,List.sum_append]
  rw [before,combined] at top
  have a := balanced i j
  obtain ⟨c,d⟩ := joint.2 i j
  unfold PoolBound at a c d
  unfold cellBill
  rw [combined]
  grind

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
