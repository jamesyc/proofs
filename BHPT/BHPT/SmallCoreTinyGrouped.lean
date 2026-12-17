module
public import BHPT.SmallCoreHybridSelection

@[expose] public section

/-! Actual site-weight books for mask tests. The grouped test reads
and the parent-first trace carry exactly the same original site
occurrences; no guessed row distribution or guessed mean is used. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid
open SafePairs MaskCoins MaskGram
open Chronology (Ledger Task)
open SampleFactorial (siteMass)
variable {b p d : Nat}

theorem grouped_pool (A : List (SampleFactorial.Site b p)) (j : Fin p) (w : Fin b→Rat) :
    rowMass (List.finRange b) (fun i => siteMass A i j*w i)=
      rowMass A (fun t => if t.pool=j then t.weight*w t.guest else 0) := by
  let I := List.finRange b
  have formula (i : Fin b) :
      siteMass A i j*w i=rowMass A (fun t => if t.guest=i ∧ t.pool=j then t.weight*w i else 0) := by
    rw [Rat.mul_comm]
    unfold siteMass
    rw [←rowMass_scale]
    apply rowMass_congr
    intro t _
    split <;> simp [Rat.mul_comm,Rat.mul_zero]
  rw [rowMass_congr I _ _ (fun i _ => formula i),rowMass_swap]
  apply rowMass_congr
  intro t tm
  by_cases same : t.pool=j
  · simp only [same,and_true,ite_true]
    rw [rowMass_congr I _ (fun i => if t.guest=i then t.weight*w t.guest else 0)]
    · rw [rowMass_point _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]
    · intro i _
      by_cases e : t.guest=i
      · simp [e]
      · simp [e]
  · simp [same,rowMass_const,Rat.zero_mul]

def groupedBook (A : Fin 4→List (SampleFactorial.Site b p)) (j : Fin p)
    (cap : ∀ g i,siteMass (A g) i j≤2) : WeightBook b :=
  ⟨fun g i => siteMass (A g) i j,fun g i => SampleFactorial.siteMass_nonneg (A g) i j,cap⟩

theorem grouped_total (A : Fin 4→List (SampleFactorial.Site b p)) (j : Fin p) (cap : ∀ g i,siteMass (A g) i j≤2)
    (g : Fin 4) :
    totalWeight (groupedBook A j cap) g=rowMass (A g) (fun t => if t.pool=j then t.weight else 0) := by
  have h := grouped_pool (A g) j (fun _ => 1)
  simp only [Rat.mul_one] at h
  exact h

theorem grouped_column (A : Fin 4→List (SampleFactorial.Site b p)) (j : Fin p) (cap : ∀ g i,siteMass (A g) i j≤2)
    (g : Fin 4) (mask : Fin b→Fin b→Bool) (x : Fin b) :
    columnWeight (groupedBook A j cap) mask g x=
      rowMass (A g) (fun t => if t.pool=j ∧ mask t.guest x=true then t.weight else 0) := by
  have h := grouped_pool (A g) j (fun i => bit mask i x)
  change rowMass (List.finRange b) (fun i => siteMass (A g) i j*_) = _
  rw [h]
  apply rowMass_congr
  intro t _
  by_cases e : t.pool=j
  · cases h : mask t.guest x <;> simp [e,h,bit,Rat.mul_one,Rat.mul_zero]
  · simp [e]

theorem grouped_joint (A : Fin 4→List (SampleFactorial.Site b p)) (j : Fin p) (cap : ∀ g i,siteMass (A g) i j≤2)
    (g : Fin 4) (mask : Fin b→Fin b→Bool) (x y : Fin b) :
    columnJoint (groupedBook A j cap) mask g x y=
      rowMass (A g) (fun t => if t.pool=j ∧ mask t.guest x=true ∧ mask t.guest y=true then t.weight else 0) := by
  have h := grouped_pool (A g) j (fun i => bit mask i x*bit mask i y)
  change rowMass (List.finRange b) (fun i => siteMass (A g) i j*_) = _
  rw [h]
  apply rowMass_congr
  intro t _
  by_cases e : t.pool=j
  · cases u : mask t.guest x <;> cases v : mask t.guest y <;>
      simp [e,u,v,bit,Rat.mul_zero]
  · simp [e]

theorem grouped_bad (A : List (SampleFactorial.Site b p)) (j : Fin p) (flag : Fin b→Bool)
    (w : Fin b→Bool) (cap : ∀ i,siteMass A i j≤u) (u0 : 0≤u) :
    rowMass A (fun t => if t.pool=j ∧ flag t.guest=true ∧ w t.guest=true then t.weight else 0)≤
      u*(((List.finRange b).filter flag).length:Rat) := by
  let L := List.finRange b
  let m := fun i => if flag i && w i then (1:Rat) else 0
  have h := grouped_pool A j m
  have e (t : SampleFactorial.Site b p) : (if t.pool=j then t.weight*m t.guest else 0)=
      (if t.pool=j ∧ flag t.guest=true ∧ w t.guest=true then t.weight else 0) := by
    unfold m
    by_cases same : t.pool=j
    · cases a : flag t.guest <;> cases c : w t.guest <;> simp_all [Rat.mul_zero,Rat.mul_one]
    · simp [same]
  rw [rowMass_congr _ _ _ (fun t _ => e t)] at h
  rw [←h]
  have one (i : Fin b) : siteMass A i j*m i≤if flag i then u else 0 := by
    unfold m
    cases a : flag i <;> cases c : w i <;> simp_all [Rat.mul_zero,Rat.mul_one,cap i]
  have p := rowMass_le L _ _ (fun i _ => one i)
  rwa [←rowMass_filter,rowMass_const] at p

namespace Walk
variable {F : Family b} {r : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b} {stop : Ledger F r→Bool}
  {policy : Policy P mode F r} {S : Ledger F r} {T : List (Task F p r)} {R : Weighted.Run b T.length}

theorem entered_task_upper (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) (f : Task F p r→Rat) (nonneg : ∀ t∈T,0≤f t) :
    rowMass (D.entered tr) (fun v => f v.base.task)≤rowMass T f := by
  obtain ⟨A,h⟩ := D.entered_tasks_prefix tr live
  rw [←rowMass_map]
  have non : ∀ t∈A,0≤f t := fun t yes => nonneg t (h.symm ▸ List.mem_append_right _ yes)
  have low := rowMass_le A (fun _ => 0) f (fun t h => non t h)
  rw [rowMass_const,Rat.zero_mul] at low
  rw [congrArg (fun U : List (Task F p r) => rowMass U f) h]
  simp only [rowMass,List.map_append,List.sum_append] at low ⊢
  grind

theorem entered_task_exact (D : Walk P mode a stop policy S T R) (tr : List (Fin b))
    (live : R.Reached tr) (safe : stop (D.realized tr)=false) (f : Task F p r→Rat) :
    rowMass (D.entered tr) (fun v => f v.base.task)=rowMass T f := by
  rw [←rowMass_map,D.entered_full tr live safe]

end Walk
end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid
