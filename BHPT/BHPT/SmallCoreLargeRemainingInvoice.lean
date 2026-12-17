module
public import BHPT.SmallCoreSmallDebris
public import BHPT.SmallCoreLargePeelRates
public import BHPT.SmallCoreFramePhysicalDonor

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers
variable {w : Nat} {A : Fin w→Tree}

private def hostCharges {α : Type} (L : List α) (f : α→Fin w) (W : List (Fin w)) : List (Fin w×Nat) :=
  (L.filter (fun u => decide (f u∈W))).map (fun u => (f u,1))

private theorem hostCharges_row {α : Type} (L : List α) (f : α→Fin w) (W : List (Fin w))
    (y : Fin w) : forestLoad (hostCharges L f W) y=
      if y∈W then (L.filter (fun u => decide (f u=y))).length else 0 := by
  unfold forestLoad hostCharges mass
  rw [List.map_map,DegreeLedger.sum_filter_as_weight]
  by_cases yW : y∈W
  · simp only [yW,ite_true]
    have one : ((L.filter (fun u => decide (f u=y))).map (fun _ => 1)).sum=
        (L.filter (fun u => decide (f u=y))).length := by
      simpa only [mass,Nat.one_mul] using mass_const (L.filter (fun u => decide (f u=y))) 1
    rw [←one,DegreeLedger.sum_filter_as_weight]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases h : f u=y
    · simp [h,yW]
    · simp [h]
  · simp only [yW,ite_false]
    have empty : (L.map (fun _ => 0)).sum=0 :=
      (mass_const L 0).trans (Nat.zero_mul _)
    refine Eq.trans ?_ empty
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases h : f u=y
    · simp [h,yW]
    · simp [h]

noncomputable def remainderInvoice (frames : List (OriginalFrame A)) (W : List (Fin w)) :
    List (Fin w×Nat) :=
  frames.flatMap (fun t => hostCharges t.2.pending (t.2.placed.image ∘ t.2.parent) W)

theorem remainder_invoice_at (frames : List (OriginalFrame A)) (W : List (Fin w)) (y : Fin w) :
    forestLoad (remainderInvoice frames W) y=
      if y∈W then mass frames (fun f => f.2.waitAt y) else 0 := by
  induction frames with
  | nil => simp [remainderInvoice,forestLoad,mass]
  | cons a tail ih =>
    have r : forestLoad (hostCharges a.2.pending (a.2.placed.image ∘ a.2.parent) W) y=
        if y∈W then a.2.waitAt y else 0 := hostCharges_row _ _ _ _
    change forestLoad (hostCharges a.2.pending (a.2.placed.image ∘ a.2.parent) W++
      remainderInvoice tail W) y=_
    have join : ∀ L R : List (Fin w×Nat),forestLoad (L++R) y=forestLoad L y+forestLoad R y :=
      fun _ _ => mass_append_exact _ _ _
    rw [join,r,ih]
    by_cases yW : y∈W <;> simp [yW,mass]

theorem remainder_invoice_total (frames : List (OriginalFrame A)) (W : List (Fin w)) (k : Nat)
    (bound : ∀ a∈frames,a.2.pending.length≤k) :
    mass (remainderInvoice frames W) Prod.snd≤frames.length*k := by
  induction frames with
  | nil => simp [remainderInvoice,mass]
  | cons a tail ih =>
    change mass (hostCharges a.2.pending (a.2.placed.image ∘ a.2.parent) W++
      remainderInvoice tail W) Prod.snd≤_
    rw [mass_append_exact,List.length_cons,Nat.succ_mul]
    have head : mass (hostCharges a.2.pending (a.2.placed.image ∘ a.2.parent) W) Prod.snd≤k := by
      unfold hostCharges mass
      rw [List.map_map]
      have length : (a.2.pending.filter (fun u => decide (a.2.placed.image (a.2.parent u)∈W))).length≤k :=
        Nat.le_trans (List.length_filter_le _ _) (bound a List.mem_cons_self)
      change mass (a.2.pending.filter (fun u => decide (a.2.placed.image (a.2.parent u)∈W))) (fun _=>1)≤k
      simpa only [mass_const,Nat.one_mul] using length
    exact Nat.le_trans (Nat.add_le_add head (ih (fun a h => bound a (List.mem_cons_of_mem _ h))))
      (Nat.le_of_eq (Nat.add_comm _ _))

end BHPT.SmallCore.Regular.Layout
